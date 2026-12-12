# Cambra guide fixtures

These chapters exercise every block kind and widget the site builds, so the site can be developed
before the guide's chapters exist. Build them with `npm run build:fixtures` or serve them with
`npm run dev:fixtures`. The outputs are written by hand and are not checked against the compiler.

1. [Programs](01-programs.md): `run`, `text stdin`, `text error`, `check`, a group of files,
   `try` buttons, `direction` and `fragment`.
2. [Services](02-services.md): `serve`, `text session`, and `reload`.
3. [Figures](03-figures.md): the `stack-map` and `tabs` widgets.

The conventions these chapters follow are in [AUTHORING.md](../../AUTHORING.md). The language is
specified in [the CHL spec](../../../docs/chl-spec.md#9-modules).
