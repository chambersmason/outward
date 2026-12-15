# Contributing

Thank you for looking. Bug reports, questions and patches are welcome.

## The most useful report

A certificate that `python/replay.py` accepts for a statement that is false, or an interval
operation whose result does not contain the exact value. Please include the certificate or the
operands. Such reports take priority over everything else.

## Development

```console
$ cargo fmt --all -- --check
$ cargo clippy --workspace --all-targets -- -D warnings
$ cargo test --workspace                       # needs python3 on the PATH for the replay tests
$ cargo test --workspace -- --ignored          # also runs the order-13 certificate (about 10 s)
$ RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
```

Without `python3` the tests that need it print a message and pass. Set
`OUTWARD_REQUIRE_PYTHON=1` to make a missing interpreter a failure, and `OUTWARD_PYTHON` to
choose one.

## Ground rules

- **The library stays `std`-only and free of `unsafe`.** Dependencies are acceptable in the
  command-line crate and in tests.
- **Rust and Python must agree.** The expression grammar, the differentiation rules and the two
  leaf tests exist twice, in `src/` and in `python/replay.py`. A change to one needs the same
  change to the other. After an intended change of the grammar or of the derivative rules,
  regenerate the fixture with `OUTWARD_BLESS=1 cargo test --test agreement` and review the
  diff.
- **The certificate format is a compatibility surface.** A change that makes old certificates
  unreadable needs a strong reason and a note in the changelog.
- **Soundness changes come with an argument.** If you touch `src/interval.rs`, the leaf tests
  or `python/replay.py`, say in the pull request why the result is still an enclosure, update
  `docs/SOUNDNESS.md` if the argument changes, and add a test that would have failed.
- **Say what is rigorous and what is not.** Floating-point code (`dd`, `ad`, `focal`, `linalg`)
  is welcome, but its documentation must not suggest guarantees it does not have.
- Public items need doc comments (`#![warn(missing_docs)]` is on).

## Scope

Things that would fit: elementary functions with a rigorous implementation and an exact
replay, a second-order (Taylor) leaf test, a proper error type, a replay in a proof assistant.
Things that probably do not: a general interval library to compete with existing ones,
arbitrary precision, rigorous integration of differential equations.

## Licensing

By contributing you agree that your contribution is licensed under MIT OR Apache-2.0, as the
rest of the project.
