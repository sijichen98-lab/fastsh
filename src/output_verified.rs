//! Formally verified AVX2 SIMD + scalar-fallback output kernels for `fastsh` (`src/output.rs`).
//!
//! Each predicate, escape-skip rule, 32-byte SIMD classifier, and loop mirrors the pure Rattle
//! crate `fastsh_output` (`fastsh-rattle-core/src/lib.rt`, `#![total]`, `0 axioms / 0 unproved`,
//! verified via `interface -> contracts -> theorem -> typing`).
//!
//! Zero external dependencies so this module can also be tested and benchmarked standalone with:
//! `rustc +stable-x86_64-pc-windows-gnu --edition 2021 --test -O -D warnings src/output_verified.rs`

const MAX_CSI_SEQ_BYTES: usize = 256;
const MAX_ANSI_STRING_SEQ_BYTES: usize = 4096;

/// Matches `fastsh_output::is_csi_body` (`specs.is_csi_body`: `0x20 <= b && b <= 0x3f`).
#[inline(always)]
fn is_csi_body(b: u8) -> bool {
    (b & 0xe0) == 0x20
}

/// Matches `fastsh_output::is_csi_final` (`specs.is_csi_final`: `0x40 <= b && b <= 0x7e`).
#[inline(always)]
fn is_csi_final(b: u8) -> bool {
    b.wrapping_sub(0x40) < 0x3f
}

/// Matches `fastsh_output::is_inter_byte` (`specs.is_inter_byte`: `0x20 <= b && b <= 0x2f`).
#[inline(always)]
fn is_inter_byte(b: u8) -> bool {
    (0x20..=0x2f).contains(&b)
}

/// Matches `fastsh_output::is_esc_final` (`specs.is_esc_final`: `0x30 <= b && b <= 0x7e`).
#[inline(always)]
fn is_esc_final(b: u8) -> bool {
    (0x30..=0x7e).contains(&b)
}

/// Matches `fastsh_output::is_string_intro` (`']' | 'P' | '_' | '^' | 'X'`).
#[inline(always)]
fn is_string_intro(b: u8) -> bool {
    matches!(b, b']' | b'P' | b'_' | b'^' | b'X')
}

/// Matches `fastsh_output::json_byte_cost` (`specs.json_cost`).
#[inline(always)]
fn json_byte_cost(b: u8) -> usize {
    match b {
        b'"' | b'\\' | b'\n' | b'\r' | b'\t' | 0x08 | 0x0c => 2,
        0x00..=0x1f => 6,
        _ => 1,
    }
}

/// Matches `fastsh_output::utf8_char_width` (`specs.utf8_width`).
#[inline(always)]
fn utf8_char_width(b: u8) -> usize {
    if b < 0x80 {
        1
    } else if b < 0xe0 {
        2
    } else if b < 0xf0 {
        3
    } else {
        4
    }
}

/// Matches `fastsh_output::skip_escape_fastsh` (`specs.skip_escape_at`).
///
/// Proven: for `i < input.len()`, returns `j` with `i < j <= input.len()`, overflow-free.
/// Preserves `j + 1 < len` (NOT `scan_end`) for ST (`ESC \`) matching `boundary_dcs`.
#[inline(always)]
fn skip_escape_fastsh(input: &[u8], i: usize) -> usize {
    let len = input.len();
    if i + 1 >= len {
        return i + 1;
    }
    let rem = len - i;
    let b1 = input[i + 1];
    if b1 == b'[' {
        // CSI: ESC [ (0x20..=0x3f)* (0x40..=0x7e)
        let scan_end = if rem > 2 + MAX_CSI_SEQ_BYTES {
            i + 2 + MAX_CSI_SEQ_BYTES
        } else {
            len
        };
        let mut j = i + 2;
        while j < scan_end && is_csi_body(input[j]) {
            j += 1;
        }
        if j < scan_end && is_csi_final(input[j]) {
            return j + 1;
        }
        if j >= len {
            return len;
        }
        return i + 2;
    }
    if is_string_intro(b1) {
        // OSC (]), DCS (P), APC (_), PM (^), SOS (X).
        // Bounded scan stops on BEL (0x07), ST (ESC \), or '\n' (preserving '\n').
        let scan_end = if rem > 2 + MAX_ANSI_STRING_SEQ_BYTES {
            i + 2 + MAX_ANSI_STRING_SEQ_BYTES
        } else {
            len
        };
        let mut j = i + 2;
        let mut closed = false;
        while j < scan_end {
            let bj = input[j];
            if bj == 0x07 {
                j += 1;
                closed = true;
                break;
            }
            if bj == 0x1b && j + 1 < len && input[j + 1] == b'\\' {
                j += 2;
                closed = true;
                break;
            }
            if bj == b'\n' {
                closed = true;
                break;
            }
            j += 1;
        }
        if closed {
            return j;
        }
        if j >= len {
            return len;
        }
        return i + 2;
    }
    if is_inter_byte(b1) {
        // ECMA-48 intermediate bytes (e.g. ESC ( B ISO-2022 charset switch) + final byte
        let scan_end = if rem > 2 + MAX_CSI_SEQ_BYTES {
            i + 2 + MAX_CSI_SEQ_BYTES
        } else {
            len
        };
        let mut j = i + 2;
        while j < scan_end && is_inter_byte(input[j]) {
            j += 1;
        }
        if j < scan_end && is_esc_final(input[j]) {
            return j + 1;
        }
        if j >= len {
            return len;
        }
        return i + 2;
    }
    if is_esc_final(b1) {
        return i + 2;
    }
    i + 1
}

/// Scalar 1:1 mirror of `fastsh_output::strip_ansi_with_offset_proved`.
pub(crate) fn strip_ansi_with_offset_scalar(bytes: &[u8], split_byte: usize) -> (Vec<u8>, usize) {
    let len = bytes.len();
    let clamped = split_byte.min(len);
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let out_ptr: *mut u8 = out.as_mut_ptr();
    let mut i = 0usize;
    let mut o = 0usize;
    let mut mapped = 0usize;
    let mut mapped_set = false;

    while i < len {
        if !mapped_set && i >= clamped {
            mapped = o;
            mapped_set = true;
        }
        let b = bytes[i];
        if b == 0x1b {
            i = skip_escape_fastsh(bytes, i);
        } else {
            // SAFETY: loop invariant proves `o <= i < len == out.capacity()`.
            unsafe {
                out_ptr.add(o).write(b);
            }
            o += 1;
            i += 1;
        }
    }
    // SAFETY: indices `0..o` were initialized and `o <= len == out.capacity()`.
    unsafe {
        out.set_len(o);
    }
    let final_split = if mapped_set { mapped } else { o };
    (out, final_split)
}

/// AVX2 1:1 mirror of `fastsh_output::strip_ansi_with_offset_proved`.
///
/// # Safety
/// Caller must ensure the current CPU supports AVX2.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn strip_ansi_with_offset_avx2(
    bytes: &[u8],
    split_byte: usize,
) -> (Vec<u8>, usize) {
    #[cfg(target_arch = "x86")]
    use core::arch::x86::*;
    #[cfg(target_arch = "x86_64")]
    use core::arch::x86_64::*;

    let len = bytes.len();
    let clamped = split_byte.min(len);
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let in_ptr = bytes.as_ptr();
    let out_ptr: *mut u8 = out.as_mut_ptr();
    let esc_vec = _mm256_set1_epi8(0x1b);

    let mut i = 0usize;
    let mut o = 0usize;
    let mut mapped = 0usize;
    let mut mapped_set = false;

    while i < len {
        if !mapped_set && i >= clamped {
            mapped = o;
            mapped_set = true;
        }
        if i + 32 <= len {
            let v = _mm256_loadu_si256(in_ptr.add(i) as *const __m256i);
            let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v, esc_vec));
            if mask == 0 {
                if !mapped_set && clamped < i + 32 {
                    mapped = o + (clamped - i);
                    mapped_set = true;
                }
                _mm256_storeu_si256(out_ptr.add(o) as *mut __m256i, v);
                i += 32;
                o += 32;
                continue;
            }
        }
        let b = *in_ptr.add(i);
        if b == 0x1b {
            i = skip_escape_fastsh(bytes, i);
        } else {
            out_ptr.add(o).write(b);
            o += 1;
            i += 1;
        }
    }
    out.set_len(o);
    let final_split = if mapped_set { mapped } else { o };
    (out, final_split)
}

/// Strips ANSI escape sequences from `bytes` while mapping `split_byte` to the output offset.
/// Dispatches to AVX2 when available on x86/x86_64, falling back to the 1:1 scalar mirror.
#[inline]
pub(crate) fn strip_ansi_with_offset_bytes(bytes: &[u8], split_byte: usize) -> (Vec<u8>, usize) {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: guarded by runtime AVX2 feature detection.
        return unsafe { strip_ansi_with_offset_avx2(bytes, split_byte) };
    }
    strip_ansi_with_offset_scalar(bytes, split_byte)
}

/// Scalar 1:1 mirror of `fastsh_output::json_escaped_len_proved`.
pub(crate) fn json_escaped_len_scalar(bytes: &[u8]) -> usize {
    let mut total = 0usize;
    for &b in bytes {
        total += json_byte_cost(b);
    }
    total
}

/// AVX2 1:1 mirror of `fastsh_output::json_block32_cost` + `fastsh_output::json_escaped_len_proved`.
///
/// Uses `(v & 0xe0) == 0` for exact unsigned `u8 < 0x20` (avoiding AVX2 signed `cmpgt`).
/// Fast path (`any_esc == 0`): adds 32 immediately.
/// Dirty path: computes `cost2_mask` (`'"' | '\\' | 0x08 | 0x09 | 0x0a | 0x0c | 0x0d`) and
/// `cost6_mask` (`< 0x20 & !short_ctrl`), returning `32 + c2 + 5 * c6` via `popcnt` with zero
/// scalar reloads.
///
/// # Safety
/// Caller must ensure the current CPU supports AVX2.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn json_escaped_len_avx2(bytes: &[u8]) -> usize {
    #[cfg(target_arch = "x86")]
    use core::arch::x86::*;
    #[cfg(target_arch = "x86_64")]
    use core::arch::x86_64::*;

    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let zero = _mm256_setzero_si256();
    let mask_e0 = _mm256_set1_epi8(0xe0u8 as i8);
    let quote_vec = _mm256_set1_epi8(b'"' as i8);
    let bslash_vec = _mm256_set1_epi8(b'\\' as i8);
    let v08 = _mm256_set1_epi8(0x08);
    let v09 = _mm256_set1_epi8(0x09);
    let v0a = _mm256_set1_epi8(0x0a);
    let v0c = _mm256_set1_epi8(0x0c);
    let v0d = _mm256_set1_epi8(0x0d);

    let mut i = 0usize;
    let mut total = 0usize;

    while len - i >= 32 {
        let v = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
        let lt_20 = _mm256_cmpeq_epi8(_mm256_and_si256(v, mask_e0), zero);
        let eq_quote = _mm256_cmpeq_epi8(v, quote_vec);
        let eq_bslash = _mm256_cmpeq_epi8(v, bslash_vec);
        let any_esc = _mm256_or_si256(_mm256_or_si256(lt_20, eq_quote), eq_bslash);
        if _mm256_movemask_epi8(any_esc) == 0 {
            total += 32;
        } else {
            let short_ctrl = _mm256_or_si256(
                _mm256_or_si256(
                    _mm256_or_si256(_mm256_cmpeq_epi8(v, v08), _mm256_cmpeq_epi8(v, v09)),
                    _mm256_or_si256(_mm256_cmpeq_epi8(v, v0a), _mm256_cmpeq_epi8(v, v0c)),
                ),
                _mm256_cmpeq_epi8(v, v0d),
            );
            let cost2 = _mm256_or_si256(_mm256_or_si256(eq_quote, eq_bslash), short_ctrl);
            // `_mm256_andnot_si256(a, b)` computes `(!a) & b`, i.e. `lt_20 & !short_ctrl`.
            let cost6 = _mm256_andnot_si256(short_ctrl, lt_20);
            let c2 = (_mm256_movemask_epi8(cost2) as u32).count_ones() as usize;
            let c6 = (_mm256_movemask_epi8(cost6) as u32).count_ones() as usize;
            total += 32 + c2 + 5 * c6;
        }
        i += 32;
    }
    while i < len {
        total += json_byte_cost(*ptr.add(i));
        i += 1;
    }
    total
}

/// Exact JSON string escape byte length (without surrounding quotes).
#[inline]
pub(crate) fn json_escaped_len_bytes(bytes: &[u8]) -> usize {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: guarded by runtime AVX2 feature detection.
        return unsafe { json_escaped_len_avx2(bytes) };
    }
    json_escaped_len_scalar(bytes)
}

/// Scalar 1:1 mirror of `fastsh_output::max_prefix_within_wire_budget_proved`.
pub(crate) fn max_prefix_within_wire_budget_scalar(bytes: &[u8], limit_wire: usize) -> usize {
    let len = bytes.len();
    let mut i = 0usize;
    let mut used = 0usize;

    while i < len {
        let rem = len - i;
        let b = bytes[i];
        let raw_w = utf8_char_width(b);
        let step = raw_w.min(rem);
        let mut w = json_byte_cost(b);
        if step >= 2 {
            w += json_byte_cost(bytes[i + 1]);
        }
        if step >= 3 {
            w += json_byte_cost(bytes[i + 2]);
        }
        if step >= 4 {
            w += json_byte_cost(bytes[i + 3]);
        }
        if w > limit_wire - used {
            return i;
        }
        used += w;
        i += step;
    }
    len
}

/// AVX2 1:1 mirror of `fastsh_output::max_prefix_within_wire_budget_proved`.
///
/// Combines the JSON-escape mask with the lane sign bit (`>= 0x80` = non-ASCII) via OR before
/// `movemask`, matching `classify_plain_ascii32` (`lt_20 | eq_quote | eq_bslash | !lt_80`).
///
/// # Safety
/// Caller must ensure the current CPU supports AVX2.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
pub(crate) unsafe fn max_prefix_within_wire_budget_avx2(
    bytes: &[u8],
    limit_wire: usize,
) -> usize {
    #[cfg(target_arch = "x86")]
    use core::arch::x86::*;
    #[cfg(target_arch = "x86_64")]
    use core::arch::x86_64::*;

    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let zero = _mm256_setzero_si256();
    let mask_e0 = _mm256_set1_epi8(0xe0u8 as i8);
    let quote_vec = _mm256_set1_epi8(b'"' as i8);
    let bslash_vec = _mm256_set1_epi8(b'\\' as i8);

    let mut i = 0usize;
    let mut used = 0usize;

    while i < len {
        let rem = len - i;
        if rem >= 32 && limit_wire - used >= 32 {
            let v = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            let lt_20 = _mm256_cmpeq_epi8(_mm256_and_si256(v, mask_e0), zero);
            let eq_quote = _mm256_cmpeq_epi8(v, quote_vec);
            let eq_bslash = _mm256_cmpeq_epi8(v, bslash_vec);
            let esc_or_non_ascii = _mm256_or_si256(
                _mm256_or_si256(_mm256_or_si256(lt_20, eq_quote), eq_bslash),
                v,
            );
            if _mm256_movemask_epi8(esc_or_non_ascii) == 0 {
                i += 32;
                used += 32;
                continue;
            }
        }
        let b = *ptr.add(i);
        let raw_w = utf8_char_width(b);
        let step = raw_w.min(rem);
        let mut w = json_byte_cost(b);
        if step >= 2 {
            w += json_byte_cost(*ptr.add(i + 1));
        }
        if step >= 3 {
            w += json_byte_cost(*ptr.add(i + 2));
        }
        if step >= 4 {
            w += json_byte_cost(*ptr.add(i + 3));
        }
        if w > limit_wire - used {
            return i;
        }
        used += w;
        i += step;
    }
    len
}

/// Maximal UTF-8-boundary-safe prefix byte offset whose JSON-escaped length is `<= limit_wire`.
#[inline]
pub(crate) fn max_prefix_within_wire_budget_str(s: &str, limit_wire: usize) -> usize {
    let bytes = s.as_bytes();
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: guarded by runtime AVX2 feature detection.
        return unsafe { max_prefix_within_wire_budget_avx2(bytes, limit_wire) };
    }
    max_prefix_within_wire_budget_scalar(bytes, limit_wire)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    // Exact pre-change reference copies from `fastsh/src/output.rs`.
    fn json_escaped_len_ref(s: &str) -> usize {
        let mut total = 0usize;
        for b in s.bytes() {
            total += match b {
                b'"' | b'\\' | b'\n' | b'\r' | b'\t' | 0x08 | 0x0c => 2,
                0x00..=0x1f => 6,
                _ => 1,
            };
        }
        total
    }

    fn max_prefix_within_wire_budget_ref(s: &str, limit_wire: usize) -> usize {
        let mut used = 0usize;
        for (idx, ch) in s.char_indices() {
            let mut buf = [0u8; 4];
            let enc = ch.encode_utf8(&mut buf);
            let w = json_escaped_len_ref(enc);
            if used + w > limit_wire {
                return idx;
            }
            used += w;
        }
        s.len()
    }

    fn strip_ansi_with_offset_ref(bytes: &[u8], split_byte: usize) -> (Vec<u8>, usize) {
        let clamped_split = split_byte.min(bytes.len());
        let mut out = Vec::with_capacity(bytes.len());
        let mut mapped_split: Option<usize> = None;
        let mut i = 0;
        while i < bytes.len() {
            if mapped_split.is_none() && i >= clamped_split {
                mapped_split = Some(out.len());
            }
            if bytes[i] == 0x1b {
                if i + 1 >= bytes.len() {
                    break;
                }
                match bytes[i + 1] {
                    b'[' => {
                        let scan_end = i.saturating_add(2 + MAX_CSI_SEQ_BYTES).min(bytes.len());
                        let mut j = i + 2;
                        while j < scan_end && (0x20..=0x3f).contains(&bytes[j]) {
                            j += 1;
                        }
                        if j < scan_end && (0x40..=0x7e).contains(&bytes[j]) {
                            i = j + 1;
                        } else if j >= bytes.len() {
                            i = bytes.len();
                        } else {
                            i += 2;
                        }
                    }
                    b']' | b'P' | b'_' | b'^' | b'X' => {
                        let scan_end = i
                            .saturating_add(2 + MAX_ANSI_STRING_SEQ_BYTES)
                            .min(bytes.len());
                        let mut j = i + 2;
                        let mut closed = false;
                        while j < scan_end {
                            if bytes[j] == 0x07 {
                                j += 1;
                                closed = true;
                                break;
                            }
                            if bytes[j] == 0x1b && j + 1 < bytes.len() && bytes[j + 1] == b'\\' {
                                j += 2;
                                closed = true;
                                break;
                            }
                            if bytes[j] == b'\n' {
                                closed = true;
                                break;
                            }
                            j += 1;
                        }
                        if closed {
                            i = j;
                        } else if j >= bytes.len() {
                            i = bytes.len();
                        } else {
                            i += 2;
                        }
                    }
                    _ => {
                        let b1 = bytes[i + 1];
                        if (0x20..=0x2f).contains(&b1) {
                            let scan_end = i.saturating_add(2 + MAX_CSI_SEQ_BYTES).min(bytes.len());
                            let mut j = i + 2;
                            while j < scan_end && (0x20..=0x2f).contains(&bytes[j]) {
                                j += 1;
                            }
                            if j < scan_end && (0x30..=0x7e).contains(&bytes[j]) {
                                i = j + 1;
                            } else if j >= bytes.len() {
                                i = bytes.len();
                            } else {
                                i += 2;
                            }
                        } else if (0x30..=0x7e).contains(&b1) {
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                }
            } else {
                out.push(bytes[i]);
                i += 1;
            }
        }
        let split = mapped_split.unwrap_or(out.len());
        (out, split)
    }

    fn check_strip_all_splits(bytes: &[u8]) {
        for split in 0..=bytes.len().saturating_add(2) {
            let expected = strip_ansi_with_offset_ref(bytes, split);
            let scalar = strip_ansi_with_offset_scalar(bytes, split);
            assert_eq!(scalar, expected, "scalar mismatch at split={split}");
            #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
            if std::is_x86_feature_detected!("avx2") {
                let avx2 = unsafe { strip_ansi_with_offset_avx2(bytes, split) };
                assert_eq!(avx2, expected, "avx2 mismatch at split={split}");
            }
        }
    }

    fn check_json_and_prefix(s: &str) {
        let bytes = s.as_bytes();
        let ref_len = json_escaped_len_ref(s);
        assert_eq!(json_escaped_len_scalar(bytes), ref_len);
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        if std::is_x86_feature_detected!("avx2") {
            assert_eq!(unsafe { json_escaped_len_avx2(bytes) }, ref_len);
        }

        let step = if s.len() > 256 {
            (ref_len / 12).max(1)
        } else {
            1
        };
        let mut limit = 0usize;
        loop {
            let expected = max_prefix_within_wire_budget_ref(s, limit);
            let scalar = max_prefix_within_wire_budget_scalar(bytes, limit);
            assert_eq!(scalar, expected, "scalar prefix mismatch at limit={limit}");
            assert!(s.is_char_boundary(scalar));
            assert!(json_escaped_len_ref(&s[..scalar]) <= limit);
            #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
            if std::is_x86_feature_detected!("avx2") {
                let avx2 = unsafe { max_prefix_within_wire_budget_avx2(bytes, limit) };
                assert_eq!(avx2, expected, "avx2 prefix mismatch at limit={limit}");
            }
            if limit > ref_len + 8 {
                break;
            }
            limit += step;
        }
    }

    #[test]
    fn predicates_match_all_256_bytes() {
        for b in 0u8..=255 {
            assert_eq!(is_csi_body(b), (0x20..=0x3f).contains(&b));
            assert_eq!(is_csi_final(b), (0x40..=0x7e).contains(&b));
            assert_eq!(is_inter_byte(b), (0x20..=0x2f).contains(&b));
            assert_eq!(is_esc_final(b), (0x30..=0x7e).contains(&b));
        }
    }

    #[test]
    fn strip_ansi_edge_cases_and_all_splits() {
        let boundary_dcs = format!("x\x1bP{}\x1b\\y", "a".repeat(MAX_ANSI_STRING_SEQ_BYTES - 1));
        let runaway_csi = format!("A\x1b[{}Ztail", "1;".repeat(MAX_CSI_SEQ_BYTES));
        let runaway_inter = format!("B\x1b({}🦀end", " ".repeat(MAX_CSI_SEQ_BYTES + 24));
        let runaway_osc = format!("pre\x1b]0;{}🦀end", "中".repeat(MAX_ANSI_STRING_SEQ_BYTES));

        let cases: Vec<Vec<u8>> = vec![
            b"".to_vec(),
            b"\x1b".to_vec(),
            b"a".to_vec(),
            (0..=255u8).collect(),
            b"0123456789abcdef0123456789abcdef".to_vec(),
            b"0123456789abcdef0123456789abcdefX".to_vec(),
            b"0123456789abcdef0123456789abcdef\x1b[31mred\x1b[0m0123456789abcdef0123456789abcdef"
                .to_vec(),
            b"\x1b(Bhello\x1b\xc3\xa9 world\x1b[31m!".to_vec(),
            b"a\x1b]0;title\x07b\x1b]8;;https://example.test\x1b\\link\x1b]8;;\x1b\\c".to_vec(),
            b"a\x1b]0;unclosed\nb\x1bPunclosed\nc\x1b_unclosed\nd\x1b^priv\x1b\\e\x1bXsos\x1b\\f"
                .to_vec(),
            b"A\x1b[31;1".to_vec(),
            b"B\x1b(((".to_vec(),
            boundary_dcs.clone().into_bytes(),
        ];

        for c in &cases {
            check_strip_all_splits(c);
        }
        assert_eq!(
            String::from_utf8(strip_ansi_with_offset_bytes(boundary_dcs.as_bytes(), 1).0).unwrap(),
            "xy"
        );
        for long in [runaway_csi, runaway_inter, runaway_osc] {
            let b = long.as_bytes();
            let mid_splits = [0, 1, 2, 31, 32, 33, b.len() / 2, b.len().saturating_sub(1), b.len()];
            for s in mid_splits {
                let expected = strip_ansi_with_offset_ref(b, s);
                assert_eq!(strip_ansi_with_offset_scalar(b, s), expected);
                assert_eq!(strip_ansi_with_offset_bytes(b, s), expected);
            }
        }
    }

    #[test]
    fn json_and_prefix_edge_cases() {
        let mut all_ctrl = String::new();
        for b in 0u8..0x80 {
            all_ctrl.push(b as char);
        }
        let samples = [
            "",
            "a",
            "0123456789abcdef0123456789abcdef",
            "0123456789abcdef0123456789abcdef\"hello\\world\n\r\t\x08\x0c\x00\x1f",
            "0123456789abcdef0123456789abcdef中文测试🦀🎉éàü",
            &all_ctrl,
            &"a".repeat(257),
            &format!("{}\x0c{}", "x".repeat(64), "🦀".repeat(40)),
        ];
        for s in samples {
            check_json_and_prefix(s);
        }
    }

    #[test]
    fn json_block32_all_control_bytes_and_high_bytes() {
        // Exact 32-byte block covering every control byte 0x00..=0x1f.
        let all_ctrl: Vec<u8> = (0x00u8..=0x1f).collect();
        let expected_ctrl = json_escaped_len_ref(&String::from_utf8(all_ctrl.clone()).unwrap());
        assert_eq!(json_escaped_len_scalar(&all_ctrl), expected_ctrl);
        assert_eq!(json_escaped_len_bytes(&all_ctrl), expected_ctrl);

        // Second 32-byte block mixing quote, backslash, DEL (0x7f), and non-ASCII bytes (0x80, 0xff).
        let mut mixed = vec![b'"', b'\\', 0x08, 0x09, 0x0a, 0x0c, 0x0d, 0x00, 0x1f, 0x7f, 0x80, 0xff];
        while mixed.len() < 32 {
            mixed.push(b'A' + (mixed.len() as u8));
        }
        let expected_mixed: usize = mixed.iter().map(|&b| json_byte_cost(b)).sum();
        assert_eq!(json_escaped_len_scalar(&mixed), expected_mixed);
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        if std::is_x86_feature_detected!("avx2") {
            assert_eq!(unsafe { json_escaped_len_avx2(&all_ctrl) }, expected_ctrl);
            assert_eq!(unsafe { json_escaped_len_avx2(&mixed) }, expected_mixed);
        }
    }

    #[inline]
    fn avx2_detected() -> bool {
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        {
            std::is_x86_feature_detected!("avx2")
        }
        #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
        {
            false
        }
    }

    struct XorShift64(u64);
    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn range(&mut self, n: usize) -> usize {
            (self.next() as usize) % n
        }
    }

    #[test]
    fn differential_fuzz_2500_cases() {
        let mut rng = XorShift64(0x9e37_79b9_7f4a_7c15);
        let tokens: &[&str] = &[
            "plain ascii text chunk 1234567890 ",
            "a",
            "\"",
            "\\",
            "\n",
            "\r",
            "\t",
            "\x08",
            "\x0c",
            "\x00",
            "\x1f",
            "\x07",
            "é",
            "中",
            "文",
            "🦀",
            "🎉",
            "\x1b",
            "\x1b[31m",
            "\x1b[38;2;255;128;0m",
            "\x1b[0m",
            "\x1b[31;1",
            "\x1b]0;title\x07",
            "\x1b]8;;https://example.test\x1b\\",
            "\x1bP1$r0 m\x1b\\",
            "\x1b_Gi=1;AAAA\x1b\\",
            "\x1b^priv\x1b\\",
            "\x1bXsos\x1b\\",
            "\x1b(B",
            "\x1b((",
            "\x1b=",
            "\x1bM",
            "\x1bé",
        ];

        for case in 0..2500 {
            let count = rng.range(24);
            let mut s = String::new();
            for _ in 0..count {
                s.push_str(tokens[rng.range(tokens.len())]);
            }
            let b = s.as_bytes();
            let split = if b.is_empty() { 0 } else { rng.range(b.len() + 4) };
            let expected = strip_ansi_with_offset_ref(b, split);
            let scalar = strip_ansi_with_offset_scalar(b, split);
            assert_eq!(scalar, expected, "fuzz strip scalar case={case}");
            let dispatched = strip_ansi_with_offset_bytes(b, split);
            assert_eq!(dispatched, expected, "fuzz strip avx2 case={case}");

            let ref_j = json_escaped_len_ref(&s);
            assert_eq!(json_escaped_len_scalar(b), ref_j, "fuzz json scalar case={case}");
            assert_eq!(json_escaped_len_bytes(b), ref_j, "fuzz json avx2 case={case}");

            let limit = rng.range(ref_j + 16);
            let ref_p = max_prefix_within_wire_budget_ref(&s, limit);
            assert_eq!(
                max_prefix_within_wire_budget_scalar(b, limit),
                ref_p,
                "fuzz prefix scalar case={case}"
            );
            assert_eq!(
                max_prefix_within_wire_budget_str(&s, limit),
                ref_p,
                "fuzz prefix avx2 case={case}"
            );
            assert!(s.is_char_boundary(ref_p));
        }
    }

    #[test]
    #[ignore]
    fn bench_output_kernels() {
        const TARGET_BYTES: usize = 32 * 1024 * 1024;
        const ITERS: usize = 5;

        let plain_line = "2026-12-24 INFO  worker: processed request id=abcdef0123456789 status=200 latency_ms=12 path=/api/v1/items\n";
        let ansi_line = "\x1b[32mINFO\x1b[0m \x1b[36m[build]\x1b[0m compiling crate `fastsh` target=x86_64-pc-windows-msvc status=\x1b[1;32mOK\x1b[0m (12ms) 中文日志\n";
        let json_line = "message: \"compiling fastsh\\\\src\\\\output.rs\"\tstatus=OK\tpayload=\"hello world 0123456789abcdef0123456789abcdef\"\n";

        let make_corpus = |line: &str| {
            let mut s = String::with_capacity(TARGET_BYTES + line.len());
            while s.len() < TARGET_BYTES {
                s.push_str(line);
            }
            s.truncate(TARGET_BYTES);
            while !s.is_char_boundary(s.len()) {
                s.pop();
            }
            s
        };

        let plain = make_corpus(plain_line);
        let ansi = make_corpus(ansi_line);
        let json_heavy = make_corpus(json_line);

        println!("=== fastsh output_verified 32 MiB release benchmark (ITERS={ITERS}) ===");
        println!("avx2 enabled: {}", avx2_detected());

        fn bench_pair(
            name: &str,
            len: usize,
            mut old_fn: impl FnMut() -> usize,
            mut new_fn: impl FnMut() -> usize,
        ) {
            let mut best_old = f64::INFINITY;
            let mut best_new = f64::INFINITY;
            let mut sink_old = 0usize;
            let mut sink_new = 0usize;
            for _ in 0..ITERS {
                let t0 = Instant::now();
                sink_old = old_fn();
                best_old = best_old.min(t0.elapsed().as_secs_f64());

                let t1 = Instant::now();
                sink_new = new_fn();
                best_new = best_new.min(t1.elapsed().as_secs_f64());
            }
            assert_eq!(sink_old, sink_new, "{name} result mismatch");
            let mb = len as f64 / (1024.0 * 1024.0);
            println!(
                "{name:<32} old: {:7.1} MB/s ({:6.2} ms) | new: {:7.1} MB/s ({:6.2} ms) | speedup: {:5.2}x",
                mb / best_old,
                best_old * 1000.0,
                mb / best_new,
                best_new * 1000.0,
                best_old / best_new,
            );
        }

        let p_bytes = plain.as_bytes();
        let a_bytes = ansi.as_bytes();
        let j_bytes = json_heavy.as_bytes();

        // Warm-check exact parity once before timing
        assert_eq!(
            strip_ansi_with_offset_ref(a_bytes, a_bytes.len() / 2),
            strip_ansi_with_offset_bytes(a_bytes, a_bytes.len() / 2)
        );
        assert_eq!(
            strip_ansi_with_offset_ref(p_bytes, p_bytes.len() / 2),
            strip_ansi_with_offset_bytes(p_bytes, p_bytes.len() / 2)
        );

        let mut p_one_esc = p_bytes.to_vec();
        p_one_esc[0] = 0x1b;
        p_one_esc[1] = b'[';
        p_one_esc[2] = b'0';
        p_one_esc[3] = b'm';
        let p_split = p_one_esc.len() / 2;
        bench_pair(
            "strip_ansi (plain + 1 ESC)",
            p_one_esc.len(),
            || {
                let (o, s) = strip_ansi_with_offset_ref(&p_one_esc, p_split);
                std::hint::black_box(o.len() ^ s)
            },
            || {
                let (o, s) = strip_ansi_with_offset_bytes(&p_one_esc, p_split);
                std::hint::black_box(o.len() ^ s)
            },
        );

        let a_split = a_bytes.len() / 2;
        bench_pair(
            "strip_ansi (heavy ANSI + UTF-8)",
            a_bytes.len(),
            || {
                let (o, s) = strip_ansi_with_offset_ref(a_bytes, a_split);
                std::hint::black_box(o.len() ^ s)
            },
            || {
                let (o, s) = strip_ansi_with_offset_bytes(a_bytes, a_split);
                std::hint::black_box(o.len() ^ s)
            },
        );

        bench_pair(
            "json_escaped_len (plain)",
            plain.len(),
            || std::hint::black_box(json_escaped_len_ref(&plain)),
            || std::hint::black_box(json_escaped_len_bytes(plain.as_bytes())),
        );

        bench_pair(
            "json_escaped_len (json-heavy)",
            json_heavy.len(),
            || std::hint::black_box(json_escaped_len_ref(&json_heavy)),
            || std::hint::black_box(json_escaped_len_bytes(json_heavy.as_bytes())),
        );

        let p_lim = plain.len() * 2;
        bench_pair(
            "max_prefix (plain, full)",
            plain.len(),
            || std::hint::black_box(max_prefix_within_wire_budget_ref(&plain, p_lim)),
            || std::hint::black_box(max_prefix_within_wire_budget_str(&plain, p_lim)),
        );

        let j_lim = j_bytes.len() * 2;
        bench_pair(
            "max_prefix (json-heavy, full)",
            json_heavy.len(),
            || std::hint::black_box(max_prefix_within_wire_budget_ref(&json_heavy, j_lim)),
            || std::hint::black_box(max_prefix_within_wire_budget_str(&json_heavy, j_lim)),
        );
    }
}
