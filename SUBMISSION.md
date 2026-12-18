# Before uploading to Palomar

This folder is intended to become the root of a public GitHub repository. No public repository or commit identifier is invented in the metadata.

1. Review the author and maintainer name, the license, the AI-assistance disclosure, and the known limitations in `formalization.yaml`. The recorded historical model details are incomplete; supply further details only if known.
2. Read `VALIDATION.md`. Resolve any outstanding build or Comparator issue before describing the package as ready for registration. A historical proof-export check is not a protected source-build check of this package.
3. On a compatible Linux host, run `lake exe cache get`, `lake build`, and `lake comparator`. Use the committed dependency pins. Palomar runs its own protected verification and independent kernels regardless of local results.
4. Push the source package to a public GitHub repository you control. Keep `.lake` and compiled outputs excluded. Copy the full 40-character SHA with `git rev-parse HEAD`.
5. Open <https://submit.palomar-registry.org/>. Supply the repository and SHA. The normal root layout uses `comparator.json` and `formalization.yaml`; no alternate project directory is needed. Leave the existing Palomar ID blank for a first registration.
6. Authenticate with GitHub and state your relationship to the substantive formalization. Save the returned status-page link. After the review, inspect its findings before choosing whether to register. This package has not been submitted or registered.

Official requirements consulted during preparation:

- <https://palomar-registry.org/how-to-submit>
- <https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md>
- <https://github.com/PalomarRegistry/PalomarTemplate>

Palomar's automated registration is not human peer review, a certificate of novelty, or an endorsement of importance.
