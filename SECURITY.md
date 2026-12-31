# Security Policy

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.

## How to report

Report security issues privately by email to **frohmanbenjamin@gmail.com**.

If GitHub private vulnerability reporting is enabled for this repository, you may instead use
**Security → Report a vulnerability** on
[GitHub](https://github.com/BenFrohman/double-kerr-schild-lean/security/advisories/new).
Private vulnerability reporting was not enabled when this file was added, so email is the
primary reporting channel.

Please do not open a public issue for a vulnerability until it has been fixed.

## What to report

- A vulnerability in this repository, its workflows, or its dependencies.
- Exposed credentials or other sensitive information.
- Any way to make a CI check pass when a proof contains `sorry`, `admit`, `native_decide`,
  or axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

## Supported versions

Security fixes apply to the current `main` branch.
