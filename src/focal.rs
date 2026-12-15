//! Focal values (Lyapunov quantities) of a planar polynomial vector field at a weak focus.
//!
//! Consider a planar field with an equilibrium at the origin whose linear part has purely
//! imaginary eigenvalues:
//!
//! ```text
//! u' = a u + b v + F_2(u, v) + ... + F_n(u, v)
//! v' = c u - a v + G_2(u, v) + ... + G_n(u, v)        with  -a^2 - b c > 0,
//! ```
//!
//! where `F_d`, `G_d` are homogeneous of degree `d`. Lyapunov's method constructs a formal series
//! `V = V_2 + V_3 + ...` with `V_2` a positive definite quadratic first integral of the linear
//! part, such that along solutions
//!
//! ```text
//! dV/dt = eta_1 V_2^2 + eta_2 V_2^3 + eta_3 V_2^4 + ...
//! ```
//!
//! The numbers `eta_k` are the focal values computed here. The origin is a *weak focus of order
//! `K`* when `eta_1 = ... = eta_{K-1} = 0` and `eta_K != 0`; the sign of `eta_K` decides
//! stability. With `V_2 = (u^2 + v^2) / 2` (the case `a = 0`, `b = -1`, `c = 1`), `eta_1` is four
//! times the classical first Lyapunov coefficient `l_1` in `r' = l_1 r^3 + ...`.
//!
//! [`focal_values`] is generic over [`Real`]: run it in `f64` for searches, in [`DD`](crate::DD)
//! for 30-digit values, or in [`Ad<DD, N>`](crate::Ad) to get the Jacobian with respect to
//! coefficients for a Newton iteration (see `examples/order13_focus.rs`). The results are
//! floating-point numbers, not enclosures; the companion `python/focus_template.py` repeats the
//! same recursion in exact rational interval arithmetic to *prove* statements about them.

use crate::linalg::{conv, solve};
use crate::real::Real;

/// Homogeneous parts of one component of a field: `forms[d][t]` is the coefficient of
/// `u^(d-t) v^t`, for `d = 0..=deg`, so `forms[d].len() == d + 1`.
pub type Forms<S> = Vec<Vec<S>>;

/// Re-expands a polynomial around the point `(x0, y0)`.
///
/// `mons` lists the monomials `((i, j), coefficient)` of a polynomial in `x, y` of degree at most
/// `deg`. The result is the same polynomial in `u = x - x0`, `v = y - y0`, as homogeneous parts
/// (see [`Forms`]). Use it to move an equilibrium to the origin before calling [`focal_values`].
///
/// # Panics
///
/// Panics if a monomial has degree larger than `deg`.
pub fn shift<S: Real>(mons: &[((usize, usize), S)], x0: S, y0: S, deg: usize) -> Forms<S> {
    let binom = |n: usize, k: usize| -> S {
        let mut r = 1.0;
        for i in 0..k {
            r = r * (n - i) as f64 / (i + 1) as f64;
        }
        S::from_f64(r)
    };
    let pow = |x: S, n: usize| (0..n).fold(S::one(), |p, _| p * x);
    let mut h: Forms<S> = (0..=deg).map(|d| vec![S::zero(); d + 1]).collect();
    for &((i, j), a) in mons {
        assert!(i + j <= deg, "shift: monomial of degree {} > {deg}", i + j);
        for s in 0..=i {
            for t in 0..=j {
                let w = binom(i, s) * binom(j, t) * pow(x0, i - s) * pow(y0, j - t);
                h[s + t][t] = h[s + t][t] + a * w;
            }
        }
    }
    h
}

/// Computes the focal values `eta_1, ..., eta_k` of the field `u' = F`, `v' = G` at the origin.
///
/// `f` and `g` hold the homogeneous parts of `F` and `G` (see [`Forms`]); index 0 (the constant
/// term) is ignored and index 1 is the linear part `f[1] = [a, b]`, `g[1] = [c, d]`. The trace is
/// ignored: `d` is taken to be `-a`. See the [module documentation](self) for the normalisation.
///
/// Returns `None` if the linear part is not of centre type (`-a^2 - b c <= 0`) or if one of the
/// linear systems of the recursion is singular in working precision.
///
/// The cost grows like `k^4` operations of `S`.
///
/// # Panics
///
/// Panics if `f` and `g` do not have the same length (at least 2), or if `f[d]` or `g[d]` does
/// not have `d + 1` entries for some `d >= 1`.
///
/// ```
/// use outward::focal::focal_values;
/// // u' = -v, v' = u - u^2 v  (a van der Pol type field): r' = -r^3/8 + ..., so eta_1 = -1/2
/// let f = vec![vec![0.0], vec![0.0, -1.0], vec![0.0; 3], vec![0.0; 4]];
/// let g = vec![vec![0.0], vec![1.0, 0.0], vec![0.0; 3], vec![0.0, -1.0, 0.0, 0.0]];
/// let eta = focal_values(&f, &g, 2).unwrap();
/// assert!((eta[0] + 0.5).abs() < 1e-14);
/// ```
pub fn focal_values<S: Real>(f: &[Vec<S>], g: &[Vec<S>], k: usize) -> Option<Vec<S>> {
    assert!(
        f.len() == g.len() && f.len() >= 2,
        "focal_values: f and g need the same number (>= 2) of homogeneous parts"
    );
    for d in 1..f.len() {
        assert!(
            f[d].len() == d + 1 && g[d].len() == d + 1,
            "focal_values: the degree-{d} parts must have {} coefficients",
            d + 1
        );
    }
    let (a, b, c) = (f[1][0], f[1][1], g[1][0]);
    let d = -a;
    let num = |x: usize| S::from_f64(x as f64);
    // V2 = sgn(c) * (c u^2 / 2 - a u v - b v^2 / 2): a first integral of the linear part,
    // positive definite exactly when the linear part is a centre.
    let sgn = if c.to_f64() > 0.0 {
        S::one()
    } else {
        -S::one()
    };
    let half = S::from_f64(0.5);
    let v2 = vec![sgn * c * half, -(sgn * a), -(sgn * b * half)];
    let disc = num(4) * v2[0] * v2[2] - v2[1] * v2[1];
    if !(v2[0].to_f64() > 0.0 && disc.to_f64() > 0.0) {
        return None;
    }
    let deg = f.len() - 1;
    // vs[m] = coefficients of the homogeneous part V_m
    let mut vs: Vec<Vec<S>> = vec![vec![], vec![], v2.clone()];
    let mut eta = Vec::with_capacity(k);
    // rp = coefficients of V2^(m/2) for the current even m
    let mut rp = v2.clone();
    for m in 3..(2 * k + 3) {
        // r = the degree-m terms of dV/dt produced by the nonlinear parts acting on lower V_j
        let mut r = vec![S::zero(); m + 1];
        for j in 2..=deg {
            let src = m + 1 - j;
            if src < 2 || src >= vs.len() {
                continue;
            }
            let v = &vs[src];
            let mm = v.len() - 1;
            let vu: Vec<S> = (0..mm).map(|i| num(mm - i) * v[i]).collect();
            let vv: Vec<S> = (0..mm).map(|i| num(i + 1) * v[i + 1]).collect();
            let t1 = conv(&vu, &f[j]);
            let t2 = conv(&vv, &g[j]);
            for i in 0..=m {
                r[i] = r[i] + t1[i] + t2[i];
            }
        }
        // dm = matrix of the linear part acting on forms of degree m
        let mut dm = vec![vec![S::zero(); m + 1]; m + 1];
        for i in 0..=m {
            if m - i > 0 {
                dm[i][i] = dm[i][i] + num(m - i) * a;
                dm[i + 1][i] = dm[i + 1][i] + num(m - i) * b;
            }
            if i > 0 {
                dm[i - 1][i] = dm[i - 1][i] + num(i) * c;
                dm[i][i] = dm[i][i] + num(i) * d;
            }
        }
        if m % 2 == 1 {
            // odd degree: the operator is invertible, V_m is determined
            vs.push(solve(dm, r.iter().map(|t| -*t).collect())?);
        } else {
            // even degree: the operator has the kernel V2^(m/2); solve the bordered system for
            // V_m (orthogonal to the kernel) and the focal value eta_(m/2 - 1)
            rp = conv(&rp, &v2);
            let mut bordered = vec![vec![S::zero(); m + 2]; m + 2];
            for i in 0..=m {
                bordered[i][..=m].copy_from_slice(&dm[i]);
                bordered[i][m + 1] = -rp[i];
            }
            bordered[m + 1][..=m].copy_from_slice(&rp);
            let mut rhs: Vec<S> = r.iter().map(|t| -*t).collect();
            rhs.push(S::zero());
            let x = solve(bordered, rhs)?;
            eta.push(x[m + 1]);
            vs.push(x[..=m].to_vec());
        }
    }
    Some(eta)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{testutil::Rng, Ad, DD};

    /// Forms for u' = -v + P2 + P3, v' = u + Q2 + Q3 with p = [P20 P11 P02 Q20 Q11 Q02 P30 P21
    /// P12 P03 Q30 Q21 Q12 Q03] (P20 is the coefficient of u^2, P11 of u v, ...).
    fn forms(p: &[f64; 14]) -> (Forms<f64>, Forms<f64>) {
        (
            vec![
                vec![0.0],
                vec![0.0, -1.0],
                p[0..3].to_vec(),
                p[6..10].to_vec(),
            ],
            vec![
                vec![0.0],
                vec![1.0, 0.0],
                p[3..6].to_vec(),
                p[10..14].to_vec(),
            ],
        )
    }

    /// Classical first Lyapunov quantity (Guckenheimer and Holmes, formula (3.4.11)) for u' = -v +
    /// f, v' = u + g: 16 l1 = f_uuu + f_uvv + g_uuv + g_vvv + f_uv (f_uu + f_vv) - g_uv (g_uu +
    /// g_vv)
    ///         - f_uu g_uu + f_vv g_vv,   r' = l1 r^3,   and eta_1 = 4 l1.
    fn eta1_formula(p: &[f64; 14]) -> f64 {
        let (fuu, fuv, fvv) = (2.0 * p[0], p[1], 2.0 * p[2]);
        let (guu, guv, gvv) = (2.0 * p[3], p[4], 2.0 * p[5]);
        let (fuuu, fuvv) = (6.0 * p[6], 2.0 * p[8]);
        let (guuv, gvvv) = (2.0 * p[11], 6.0 * p[13]);
        let s = fuuu + fuvv + guuv + gvvv + fuv * (fuu + fvv) - guv * (guu + gvv) - fuu * guu
            + fvv * gvv;
        4.0 * s / 16.0
    }

    fn random_cubic(r: &mut Rng) -> [f64; 14] {
        let mut p = [0.0; 14];
        for x in p.iter_mut() {
            *x = r.uniform(-1.0, 1.0);
        }
        p
    }

    #[test]
    fn first_focal_value_matches_the_classical_formula() {
        let mut r = Rng::new(5);
        for _ in 0..50 {
            let p = random_cubic(&mut r);
            let (f, g) = forms(&p);
            let e = focal_values(&f, &g, 2).unwrap();
            let want = eta1_formula(&p);
            assert!((e[0] - want).abs() < 1e-12, "eta_1 = {} vs {}", e[0], want);
        }
    }

    #[test]
    fn van_der_pol_type() {
        // u' = -v, v' = u - u^2 v: r' = -r^3/8 + ..., so eta_1 = -1/2
        let mut p = [0.0; 14];
        p[11] = -1.0;
        let (f, g) = forms(&p);
        assert!((focal_values(&f, &g, 3).unwrap()[0] + 0.5).abs() < 1e-14);
    }

    #[test]
    fn centres_have_zero_focal_values() {
        // Hamiltonian H = (u^2 + v^2)/2 + H3 + H4: u' = -H_v, v' = H_u is a centre.
        // H3 = c0 u^3 + c1 u^2 v + c2 u v^2 + c3 v^3, H4 = c4 u^4 + ... + c8 v^4
        let mut r = Rng::new(9);
        for _ in 0..10 {
            let c: Vec<f64> = (0..9).map(|_| r.uniform(-1.0, 1.0)).collect();
            let f = vec![
                vec![0.0],
                vec![0.0, -1.0],
                vec![-c[1], -2.0 * c[2], -3.0 * c[3]],
                vec![-c[5], -2.0 * c[6], -3.0 * c[7], -4.0 * c[8]],
            ];
            let g = vec![
                vec![0.0],
                vec![1.0, 0.0],
                vec![3.0 * c[0], 2.0 * c[1], c[2]],
                vec![4.0 * c[4], 3.0 * c[5], 2.0 * c[6], c[7]],
            ];
            for e in focal_values(&f, &g, 4).unwrap() {
                assert!(e.abs() < 1e-9, "focal value {} of a Hamiltonian centre", e);
            }
        }
        // reversible (u -> -u, t -> -t) quadratic system: u' = -v + a u^2 + b v^2, v' = u + c u v
        let f = vec![vec![0.0], vec![0.0, -1.0], vec![0.3, 0.0, -0.7]];
        let g = vec![vec![0.0], vec![1.0, 0.0], vec![0.0, 0.45, 0.0]];
        for e in focal_values(&f, &g, 4).unwrap() {
            assert!(e.abs() < 1e-10);
        }
    }

    #[test]
    fn rejects_saddles() {
        let f = vec![vec![0.0], vec![0.0, 1.0], vec![0.1, 0.0, 0.0]];
        let g = vec![vec![0.0], vec![1.0, 0.0], vec![0.0, 0.2, 0.0]];
        assert!(focal_values(&f, &g, 2).is_none());
    }

    #[test]
    fn double_double_with_derivatives_matches_f64() {
        // general rational linear part: -a^2 - b c = 2.25 > 0
        let mut r = Rng::new(3);
        let p = random_cubic(&mut r);
        let (a, b, c) = (0.5, -1.25, 2.0);
        let f = vec![vec![0.0], vec![a, b], p[0..3].to_vec(), p[6..10].to_vec()];
        let g = vec![vec![0.0], vec![c, -a], p[3..6].to_vec(), p[10..14].to_vec()];
        let e = focal_values(&f, &g, 3).unwrap();
        // the same in Ad<DD, 1>, differentiating with respect to the u^2 coefficient of F
        type A = Ad<DD, 1>;
        let lift = |m: &Forms<f64>, is_f: bool| -> Forms<A> {
            m.iter()
                .enumerate()
                .map(|(d, row)| {
                    row.iter()
                        .enumerate()
                        .map(|(t, x)| {
                            if is_f && d == 2 && t == 0 {
                                A::var(DD::new(*x), 0)
                            } else {
                                A::cst(DD::new(*x))
                            }
                        })
                        .collect()
                })
                .collect()
        };
        let ge = focal_values(&lift(&f, true), &lift(&g, false), 3).unwrap();
        for i in 0..3 {
            assert!((ge[i].v.to_f64() - e[i]).abs() < 1e-9 * (1.0 + e[i].abs()));
        }
        let h = 1e-6;
        let (mut fp, mut fm) = (f.clone(), f.clone());
        fp[2][0] += h;
        fm[2][0] -= h;
        let fd = (focal_values(&fp, &g, 1).unwrap()[0] - focal_values(&fm, &g, 1).unwrap()[0])
            / (2.0 * h);
        assert!((ge[0].g[0].to_f64() - fd).abs() < 1e-6 * (1.0 + fd.abs()));
    }

    #[test]
    fn agrees_with_the_exact_certificate_template() {
        // u' = -v + u^2 + u^3/2, v' = u + c u^2 + c u v: eta_1 = (3 - 4c - 2c^2)/4 vanishes at
        // c = (sqrt(10) - 2)/2, where python/focus_template.py certifies eta_2 = 0.3514235376...
        // (tests/fixtures/focus_order2_problem.py)
        let eta = |c: f64| {
            let f = vec![
                vec![0.0],
                vec![0.0, -1.0],
                vec![1.0, 0.0, 0.0],
                vec![0.5, 0.0, 0.0, 0.0],
            ];
            let g = vec![vec![0.0], vec![1.0, 0.0], vec![c, c, 0.0], vec![0.0; 4]];
            focal_values(&f, &g, 2).unwrap()
        };
        let c = (10f64.sqrt() - 2.0) / 2.0;
        let e = eta(c);
        assert!(e[0].abs() < 1e-14, "eta_1 = {}", e[0]);
        assert!((e[1] - 0.35142353765).abs() < 1e-9, "eta_2 = {}", e[1]);
        let e = eta(0.25);
        assert!((e[0] - (3.0 - 4.0 * 0.25 - 2.0 * 0.0625) / 4.0).abs() < 1e-14);
    }

    #[test]
    fn shift_moves_the_expansion_point() {
        // p(x, y) = x^2 y + 3 at (1, 2): u = x - 1, v = y - 2
        // p = (u+1)^2 (v+2) + 3 = 5 + 4u + v + 2u^2 + 2uv + u^2 v
        let h = shift(&[((2, 1), 1.0), ((0, 0), 3.0)], 1.0, 2.0, 3);
        assert_eq!(h[0], vec![5.0]);
        assert_eq!(h[1], vec![4.0, 1.0]);
        assert_eq!(h[2], vec![2.0, 2.0, 0.0]);
        assert_eq!(h[3], vec![0.0, 1.0, 0.0, 0.0]);
    }
}
