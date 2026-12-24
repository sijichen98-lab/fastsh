//! Formally verified SSRF IPv4/IPv6 & CIDR allowlist security kernel for `fastsh` (`src/web.rs`).
//!
//! Each predicate, mask helper, and allowlist loop mirrors the pure Rattle crate `fastsh_ssrf`
//! (`fastsh-ssrf-core/src/lib.rt`, `#![total]`, `0 axioms / 0 unproved`, verified via
//! `interface -> contracts -> theorem -> typing`).
//!
//! Security fix over upstream `src/web.rs`: `is_credential_v6` also classifies IPv4-embedded
//! IPv6 encodings (`::ffff:0:0/96`, `::/96`, `::ffff:0:0:0/96`, `64:ff9b::/96`) wrapping cloud
//! credential IPv4s (`169.254.169.254`, `169.254.170.2`), so wide IPv6 allowlists such as
//! `FASTSH_SSRF_ALLOW_CIDRS="::/0"` can never bypass credential endpoint protection.
//!
//! Zero external dependencies so this module can also be tested standalone with:
//! `rustc +stable-x86_64-pc-windows-gnu --edition 2021 --test -O -D warnings src/web_ssrf_verified.rs`

use std::net::IpAddr;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum IpCidr {
    V4 { net: u32, mask: u32 },
    V6 {
        net_hi: u64,
        net_lo: u64,
        mask_hi: u64,
        mask_lo: u64,
    },
}

/// Mirrors `fastsh_ssrf::cidr_v4_mask`. Shift-safe for `prefix <= 32`.
#[inline(always)]
pub(crate) fn cidr_v4_mask(prefix: u32) -> u32 {
    debug_assert!(prefix <= 32);
    if prefix == 0 {
        0
    } else {
        u32::MAX << (32 - prefix)
    }
}

/// Mirrors `fastsh_ssrf::cidr_u64_mask`. Shift-safe for `prefix <= 64`.
#[inline(always)]
fn cidr_u64_mask(prefix: u32) -> u64 {
    debug_assert!(prefix <= 64);
    if prefix == 0 {
        0
    } else {
        u64::MAX << (64 - prefix)
    }
}

/// Mirrors `fastsh_ssrf::cidr_v6_mask`. Shift-safe for `prefix <= 128`.
#[inline(always)]
pub(crate) fn cidr_v6_mask(prefix: u32) -> (u64, u64) {
    debug_assert!(prefix <= 128);
    if prefix <= 64 {
        (cidr_u64_mask(prefix), 0)
    } else {
        (u64::MAX, cidr_u64_mask(prefix - 64))
    }
}

#[inline(always)]
fn pack_v4(o: [u8; 4]) -> u32 {
    (o[0] as u32) * 16_777_216 + (o[1] as u32) * 65_536 + (o[2] as u32) * 256 + (o[3] as u32)
}

#[inline(always)]
fn pack_v6_hi(s: [u16; 8]) -> u64 {
    (s[0] as u64) * 281_474_976_710_656
        + (s[1] as u64) * 4_294_967_296
        + (s[2] as u64) * 65_536
        + (s[3] as u64)
}

#[inline(always)]
fn pack_v6_lo(s: [u16; 8]) -> u64 {
    (s[4] as u64) * 281_474_976_710_656
        + (s[5] as u64) * 4_294_967_296
        + (s[6] as u64) * 65_536
        + (s[7] as u64)
}

/// Mirrors `fastsh_ssrf::cidr_v4_contains`.
#[inline(always)]
fn cidr_v4_contains(net: u32, mask: u32, addr: u32) -> bool {
    (addr & mask) == net
}

/// Mirrors `fastsh_ssrf::cidr_v6_contains`.
#[inline(always)]
fn cidr_v6_contains(
    net_hi: u64,
    net_lo: u64,
    mask_hi: u64,
    mask_lo: u64,
    hi: u64,
    lo: u64,
) -> bool {
    (hi & mask_hi) == net_hi && (lo & mask_lo) == net_lo
}

impl IpCidr {
    pub(crate) fn parse(raw: &str) -> Option<Self> {
        let s = raw.trim();
        if s.is_empty() {
            return None;
        }
        let (addr_s, prefix_opt) = match s.split_once('/') {
            Some((a, p)) => (a.trim(), Some(p.trim())),
            None => (s, None),
        };
        let ip: IpAddr = addr_s
            .trim_start_matches('[')
            .trim_end_matches(']')
            .parse()
            .ok()?;
        match ip {
            IpAddr::V4(v4) => {
                let prefix: u32 = match prefix_opt {
                    Some(p) => p.parse().ok()?,
                    None => 32,
                };
                if prefix > 32 {
                    return None;
                }
                let mask = cidr_v4_mask(prefix);
                let addr = pack_v4(v4.octets());
                Some(Self::V4 {
                    net: addr & mask,
                    mask,
                })
            }
            IpAddr::V6(v6) => {
                let prefix: u32 = match prefix_opt {
                    Some(p) => p.parse().ok()?,
                    None => 128,
                };
                if prefix > 128 {
                    return None;
                }
                let (mask_hi, mask_lo) = cidr_v6_mask(prefix);
                let seg = v6.segments();
                let hi = pack_v6_hi(seg);
                let lo = pack_v6_lo(seg);
                Some(Self::V6 {
                    net_hi: hi & mask_hi,
                    net_lo: lo & mask_lo,
                    mask_hi,
                    mask_lo,
                })
            }
        }
    }

    pub(crate) fn is_one_address(&self) -> bool {
        match *self {
            Self::V4 { mask, .. } => mask == u32::MAX,
            Self::V6 {
                mask_hi, mask_lo, ..
            } => mask_hi == u64::MAX && mask_lo == u64::MAX,
        }
    }

    pub(crate) fn contains(&self, ip: IpAddr) -> bool {
        match (*self, ip) {
            (Self::V4 { net, mask }, IpAddr::V4(v4)) => {
                cidr_v4_contains(net, mask, pack_v4(v4.octets()))
            }
            (
                Self::V6 {
                    net_hi,
                    net_lo,
                    mask_hi,
                    mask_lo,
                },
                IpAddr::V6(v6),
            ) => {
                let seg = v6.segments();
                cidr_v6_contains(net_hi, net_lo, mask_hi, mask_lo, pack_v6_hi(seg), pack_v6_lo(seg))
            }
            _ => false,
        }
    }
}

/// Mirrors `fastsh_ssrf::is_credential_v4`.
#[inline(always)]
pub(crate) fn is_credential_v4(o0: u8, o1: u8, o2: u8, o3: u8) -> bool {
    (o0 == 169 && o1 == 254 && o2 == 169 && o3 == 254)
        || (o0 == 169 && o1 == 254 && o2 == 170 && o3 == 2)
}

/// Mirrors `fastsh_ssrf::is_credential_v6`.
/// Blocks AWS IPv6 IMDS (`fd00:ec2::254`) AND IPv4-embedded encodings of IPv4 credential endpoints
/// (`::ffff:169.254.169.254`, `::169.254.169.254`, `::ffff:0:169.254.169.254`, `64:ff9b::169.254.169.254`,
/// and the corresponding `169.254.170.2` forms).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn is_credential_v6(
    s0: u16,
    s1: u16,
    s2: u16,
    s3: u16,
    s4: u16,
    s5: u16,
    s6: u16,
    s7: u16,
) -> bool {
    let aws_v6 = s0 == 0xfd00
        && s1 == 0x0ec2
        && s2 == 0
        && s3 == 0
        && s4 == 0
        && s5 == 0
        && s6 == 0
        && s7 == 0x0254;
    let cred_tail = (s6 == 0xa9fe && s7 == 0xa9fe) || (s6 == 0xa9fe && s7 == 0xaa02);
    let v4_mapped = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0 && s5 == 0xffff;
    let v4_compat = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0 && s5 == 0;
    let v4_trans = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0xffff && s5 == 0;
    let nat64 = s0 == 0x0064 && s1 == 0xff9b && s2 == 0 && s3 == 0 && s4 == 0 && s5 == 0;
    aws_v6 || ((v4_mapped || v4_compat || v4_trans || nat64) && cred_tail)
}

/// Mirrors `fastsh_ssrf::is_ipv4_allowed`.
#[inline(always)]
pub(crate) fn is_ipv4_allowed(o0: u8, o1: u8, o2: u8, o3: u8, allow_loopback: bool) -> bool {
    let _ = o3;
    if o0 == 127 {
        return allow_loopback;
    }
    let blocked = o0 == 0
        || o0 == 10
        || (o0 == 100 && (o1 & 0xc0) == 64)
        || (o0 == 169 && o1 == 254)
        || (o0 == 172 && (o1 & 0xf0) == 16)
        || (o0 == 192 && o1 == 0 && o2 == 0)
        || (o0 == 192 && o1 == 0 && o2 == 2)
        || (o0 == 192 && o1 == 168)
        || (o0 == 192 && o1 == 88 && o2 == 99)
        || (o0 == 198 && (o1 & 0xfe) == 18)
        || (o0 == 198 && o1 == 51 && o2 == 100)
        || (o0 == 203 && o1 == 0 && o2 == 113)
        || o0 >= 224;
    !blocked
}

/// Mirrors `fastsh_ssrf::is_ipv6_allowed`.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn is_ipv6_allowed(
    s0: u16,
    s1: u16,
    s2: u16,
    s3: u16,
    s4: u16,
    s5: u16,
    s6: u16,
    s7: u16,
    allow_loopback: bool,
) -> bool {
    let is_loopback = s0 == 0
        && s1 == 0
        && s2 == 0
        && s3 == 0
        && s4 == 0
        && s5 == 0
        && s6 == 0
        && s7 == 1;
    if is_loopback {
        return allow_loopback;
    }
    let is_unspecified = s0 == 0
        && s1 == 0
        && s2 == 0
        && s3 == 0
        && s4 == 0
        && s5 == 0
        && s6 == 0
        && s7 == 0;
    let is_multicast = s0 >= 0xff00;
    let is_v4_mapped = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0 && s5 == 0xffff;
    let is_v4_compat = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0 && s5 == 0;
    let is_v4_trans = s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && s4 == 0xffff && s5 == 0;
    let blocked = is_unspecified
        || is_multicast
        || is_v4_mapped
        || is_v4_compat
        || is_v4_trans
        || (s0 == 0x0064 && s1 == 0xff9b)
        || (s0 == 0x0100 && s1 == 0 && s2 == 0 && s3 == 0)
        || (s0 == 0x2001 && s1 == 0)
        || (s0 == 0x2001 && s1 == 0x0002 && s2 == 0)
        || (s0 == 0x2001 && (0x0010..0x0030).contains(&s1))
        || (s0 == 0x2001 && s1 == 0x0db8)
        || (s0 == 0x3fff && s1 < 0x1000)
        || s0 == 0x2002
        || (s0 & 0xfe00) == 0xfc00
        || (s0 & 0xffc0) == 0xfe80
        || (s0 & 0xffc0) == 0xfec0;
    !blocked
}

/// Wrapper dispatching to Rattle-verified `is_ipv4_allowed` / `is_ipv6_allowed`.
#[inline]
pub(crate) fn is_ip_allowed(ip: IpAddr, allow_loopback: bool) -> bool {
    match ip {
        IpAddr::V4(v4) => {
            let [o0, o1, o2, o3] = v4.octets();
            is_ipv4_allowed(o0, o1, o2, o3, allow_loopback)
        }
        IpAddr::V6(v6) => {
            let [s0, s1, s2, s3, s4, s5, s6, s7] = v6.segments();
            is_ipv6_allowed(s0, s1, s2, s3, s4, s5, s6, s7, allow_loopback)
        }
    }
}

/// Wrapper mirroring `fastsh_ssrf::is_ipv4_allowed_with_cidrs` and `is_ipv6_allowed_with_cidrs`.
/// Wide CIDRs can never allow cloud credential endpoints, including IPv4-embedded IPv6 forms.
pub(crate) fn is_ip_allowed_with_allowlist(
    ip: IpAddr,
    allow_loopback: bool,
    allow_cidrs: &[IpCidr],
) -> bool {
    if is_ip_allowed(ip, allow_loopback) {
        return true;
    }
    let cred = match ip {
        IpAddr::V4(v4) => {
            let [o0, o1, o2, o3] = v4.octets();
            is_credential_v4(o0, o1, o2, o3)
        }
        IpAddr::V6(v6) => {
            let [s0, s1, s2, s3, s4, s5, s6, s7] = v6.segments();
            is_credential_v6(s0, s1, s2, s3, s4, s5, s6, s7)
        }
    };
    allow_cidrs
        .iter()
        .any(|c| c.contains(ip) && (c.is_one_address() || !cred))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::{Ipv4Addr, Ipv6Addr};

    fn is_ip_allowed_ref(ip: IpAddr, allow_loopback: bool) -> bool {
        match ip {
            IpAddr::V4(v4) => {
                let oct = v4.octets();
                if v4.is_loopback() {
                    return allow_loopback;
                }
                let blocked_common = oct[0] == 0
                    || oct[0] == 10
                    || (oct[0] == 100 && (oct[1] & 0xc0) == 64)
                    || (oct[0] == 169 && oct[1] == 254)
                    || (oct[0] == 172 && (oct[1] & 0xf0) == 16)
                    || (oct[0] == 192 && oct[1] == 0 && oct[2] == 0)
                    || (oct[0] == 192 && oct[1] == 0 && oct[2] == 2)
                    || (oct[0] == 192 && oct[1] == 168)
                    || (oct[0] == 192 && oct[1] == 88 && oct[2] == 99)
                    || (oct[0] == 198 && (oct[1] & 0xfe) == 18)
                    || (oct[0] == 198 && oct[1] == 51 && oct[2] == 100)
                    || (oct[0] == 203 && oct[1] == 0 && oct[2] == 113)
                    || oct[0] >= 224
                    || v4.is_private()
                    || v4.is_link_local()
                    || v4.is_unspecified()
                    || v4.is_broadcast()
                    || v4.is_multicast()
                    || v4.is_documentation();
                !blocked_common
            }
            IpAddr::V6(v6) => {
                if v6.is_loopback() {
                    return allow_loopback;
                }
                let seg = v6.segments();
                let is_v4_mapped = v6.to_ipv4_mapped().is_some()
                    || (seg[0] == 0
                        && seg[1] == 0
                        && seg[2] == 0
                        && seg[3] == 0
                        && seg[4] == 0
                        && seg[5] == 0xffff);
                let is_v4_compat = seg[0] == 0
                    && seg[1] == 0
                    && seg[2] == 0
                    && seg[3] == 0
                    && seg[4] == 0
                    && seg[5] == 0;
                let blocked_common = v6.is_unspecified()
                    || v6.is_multicast()
                    || is_v4_mapped
                    || is_v4_compat
                    || (seg[..4] == [0; 4] && seg[4] == 0xffff && seg[5] == 0)
                    || (seg[0] == 0x0064 && seg[1] == 0xff9b)
                    || (seg[0] == 0x0100 && seg[1] == 0 && seg[2] == 0 && seg[3] == 0)
                    || (seg[0] == 0x2001 && seg[1] == 0)
                    || (seg[0] == 0x2001 && seg[1] == 0x0002 && seg[2] == 0)
                    || (seg[0] == 0x2001 && (0x10..0x30).contains(&seg[1]))
                    || (seg[0] == 0x2001 && seg[1] == 0x0db8)
                    || (seg[0] == 0x3fff && seg[1] < 0x1000)
                    || seg[0] == 0x2002
                    || (seg[0] & 0xfe00) == 0xfc00
                    || (seg[0] & 0xffc0) == 0xfe80
                    || (seg[0] & 0xffc0) == 0xfec0;
                !blocked_common
            }
        }
    }

    #[test]
    fn exhaustive_ipv4_first_two_octets_match_ref_and_std() {
        for o0 in 0u8..=255 {
            for o1 in 0u8..=255 {
                for o2 in [0u8, 1, 2, 51, 88, 99, 100, 113, 168, 169, 170, 255] {
                    let ip = IpAddr::V4(Ipv4Addr::new(o0, o1, o2, 1));
                    for lo in [false, true] {
                        assert_eq!(
                            is_ip_allowed(ip, lo),
                            is_ip_allowed_ref(ip, lo),
                            "mismatch for {ip} (allow_loopback={lo})"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn exhaustive_ipv6_first_segment_matches_ref() {
        for s0 in 0u16..=0xffff {
            for s1 in [0u16, 0x0002, 0x000f, 0x0010, 0x002f, 0x0030, 0x0db8, 0x0fff, 0x1000, 0xff9b] {
                let ip = IpAddr::V6(Ipv6Addr::new(s0, s1, 0, 0, 0, 0, 0, 1));
                for lo in [false, true] {
                    assert_eq!(
                        is_ip_allowed(ip, lo),
                        is_ip_allowed_ref(ip, lo),
                        "mismatch for {ip} (allow_loopback={lo})"
                    );
                }
            }
        }
    }

    #[test]
    fn exhaustive_cidr_prefixes_v4_and_v6() {
        for p in 0u32..=32 {
            let m = cidr_v4_mask(p);
            let expected = if p == 0 { 0 } else { !0u32 << (32 - p) };
            assert_eq!(m, expected);
            let c = IpCidr::parse(&format!("10.20.30.40/{p}")).unwrap();
            assert_eq!(c.is_one_address(), p == 32);
            assert!(c.contains("10.20.30.40".parse().unwrap()));
        }
        assert!(IpCidr::parse("10.0.0.0/33").is_none());

        for p in 0u32..=128 {
            let (mh, ml) = cidr_v6_mask(p);
            let full = ((mh as u128) << 64) | (ml as u128);
            let expected = if p == 0 { 0 } else { !0u128 << (128 - p) };
            assert_eq!(full, expected, "v6 mask mismatch at /{p}");
            let c = IpCidr::parse(&format!("2001:db8::1/{p}")).unwrap();
            assert_eq!(c.is_one_address(), p == 128);
            assert!(c.contains("2001:db8::1".parse().unwrap()));
        }
        assert!(IpCidr::parse("::1/129").is_none());
    }

    #[test]
    fn ipv4_embedded_ipv6_credentials_blocked_under_wide_allowlists() {
        let wide_v6 = [
            IpCidr::parse("::/0").unwrap(),
            IpCidr::parse("::ffff:0:0/96").unwrap(),
            IpCidr::parse("::/96").unwrap(),
            IpCidr::parse("::ffff:0:0:0/96").unwrap(),
            IpCidr::parse("64:ff9b::/96").unwrap(),
        ];
        let cred_ips = [
            "169.254.169.254",
            "169.254.170.2",
            "fd00:ec2::254",
            "::ffff:169.254.169.254",
            "::ffff:169.254.170.2",
            "::169.254.169.254",
            "::169.254.170.2",
            "::ffff:0:169.254.169.254",
            "::ffff:0:169.254.170.2",
            "64:ff9b::169.254.169.254",
            "64:ff9b::169.254.170.2",
        ];
        let wide_v4 = [
            IpCidr::parse("0.0.0.0/0").unwrap(),
            IpCidr::parse("169.254.0.0/16").unwrap(),
        ];
        let mut all_wide = Vec::new();
        all_wide.extend_from_slice(&wide_v4);
        all_wide.extend_from_slice(&wide_v6);

        for s in cred_ips {
            let ip: IpAddr = s.parse().unwrap();
            assert!(!is_ip_allowed(ip, false), "base allow must block {ip}");
            assert!(!is_ip_allowed(ip, true), "loopback allow must block {ip}");
            assert!(
                !is_ip_allowed_with_allowlist(ip, false, &all_wide),
                "wide CIDR must NEVER allow credential IP {ip}"
            );
            // Explicit single-host /32 or /128 remains allowed.
            let exact = IpCidr::parse(s).unwrap();
            assert!(exact.is_one_address());
            assert!(
                is_ip_allowed_with_allowlist(ip, false, &[exact]),
                "explicit single-host CIDR should allow {ip}"
            );
        }

        // Non-credential address inside ::ffff:0:0/96 is still allowed when explicitly allowlisted.
        let non_cred: IpAddr = "::ffff:10.1.2.3".parse().unwrap();
        assert!(is_ip_allowed_with_allowlist(non_cred, false, &wide_v6));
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
    }

    #[test]
    fn differential_fuzz_10000_ips() {
        let mut rng = XorShift64(0xd1b5_4a32_d192_ed03);
        for _ in 0..5000 {
            let v = rng.next();
            let ip = IpAddr::V4(Ipv4Addr::from(v as u32));
            for lo in [false, true] {
                assert_eq!(is_ip_allowed(ip, lo), is_ip_allowed_ref(ip, lo));
            }
        }
        for _ in 0..5000 {
            let hi = rng.next();
            let lo = rng.next();
            let addr = ((hi as u128) << 64) | (lo as u128);
            let ip = IpAddr::V6(Ipv6Addr::from(addr));
            for lb in [false, true] {
                assert_eq!(is_ip_allowed(ip, lb), is_ip_allowed_ref(ip, lb));
            }
        }
    }
}
