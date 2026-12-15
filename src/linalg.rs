//! A small dense linear solver, generic over [`Real`].
//!
//! This is what the focal-value recursion needs and what a Newton iteration in double-double
//! precision needs; it is not a linear-algebra library.

use crate::real::Real;

/// Solves the square system `m x = r` by Gaussian elimination with partial pivoting.
///
/// Returns `None` if a pivot is exactly zero (the matrix is singular to working precision).
/// The result is a floating-point solution, not an enclosure.
///
/// # Panics
///
/// Panics if `m` is not `n x n` with `n = r.len()`.
///
/// ```
/// let x = outward::linalg::solve(vec![vec![2.0, 1.0], vec![1.0, 3.0]], vec![3.0, 5.0]).unwrap();
/// assert!((x[0] - 0.8).abs() < 1e-15 && (x[1] - 1.4).abs() < 1e-15);
/// ```
pub fn solve<S: Real>(mut m: Vec<Vec<S>>, mut r: Vec<S>) -> Option<Vec<S>> {
    let n = r.len();
    assert!(
        m.len() == n && m.iter().all(|row| row.len() == n),
        "solve: the matrix must be {n} x {n}"
    );
    for c in 0..n {
        let mut p = c;
        for i in c + 1..n {
            if m[i][c].abs() > m[p][c].abs() {
                p = i;
            }
        }
        if m[p][c].to_f64() == 0.0 {
            return None;
        }
        m.swap(c, p);
        r.swap(c, p);
        let (top, rest) = m.split_at_mut(c + 1);
        let pivot_row = &top[c];
        for (row, ri) in rest.iter_mut().zip(c + 1..n) {
            if row[c].to_f64() == 0.0 {
                continue;
            }
            let f = row[c] / pivot_row[c];
            for j in c..n {
                row[j] = row[j] - f * pivot_row[j];
            }
            r[ri] = r[ri] - f * r[c];
        }
    }
    let mut x = vec![S::zero(); n];
    for i in (0..n).rev() {
        let mut s = r[i];
        for j in i + 1..n {
            s = s - m[i][j] * x[j];
        }
        x[i] = s / m[i][i];
    }
    Some(x)
}

/// Coefficients of the product of two polynomials (or of two binary forms of fixed degrees).
pub(crate) fn conv<S: Real>(a: &[S], b: &[S]) -> Vec<S> {
    let mut o = vec![S::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            o[i + j] = o[i + j] + *x * *y;
        }
    }
    o
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::DD;

    #[test]
    fn solves_and_detects_singular() {
        assert!(solve(vec![vec![1.0, 2.0], vec![2.0, 4.0]], vec![1.0, 1.0]).is_none());
        // a pivot swap is needed here
        let x = solve(vec![vec![0.0, 1.0], vec![1.0, 0.0]], vec![2.0, 3.0]).unwrap();
        assert_eq!(x, vec![3.0, 2.0]);
        let h: Vec<Vec<DD>> = (0..4)
            .map(|i| {
                (0..4)
                    .map(|j| DD::ONE / DD::new((i + j + 1) as f64))
                    .collect()
            })
            .collect();
        let x = solve(h.clone(), vec![DD::ONE; 4]).unwrap();
        for row in &h {
            let s = row.iter().zip(&x).fold(DD::ZERO, |s, (a, b)| s + *a * *b);
            assert!((s - DD::ONE).to_f64().abs() < 1e-25);
        }
        assert_eq!(conv(&[1.0, 1.0], &[1.0, -1.0]), vec![1.0, 0.0, -1.0]);
    }
}
