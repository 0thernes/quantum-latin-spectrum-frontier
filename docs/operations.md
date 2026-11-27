<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Operations, Archival Mirroring & Recovery

## Offsite Archival Mirrors & Backups
1. **Primary Git Remote:** `https://github.com/0thernes/quantum-latin-spectrum-frontier`
2. **Master Research Archive Submodule:** Pinned to exact release commit `v1.0.0` in `https://github.com/0thernes/0thernes-research-archive` under archive ID `0TH-2026-022`.
3. **Software Heritage Long-Term Preservation:** Submitted via Save Code Now for permanent SWHID preservation.
4. **Offline Git Bundle Backup:**
   ```bash
   git bundle create quantum-latin-spectrum-frontier-v1.0.0.bundle --all
   git bundle verify quantum-latin-spectrum-frontier-v1.0.0.bundle
   ```

## Cryptographic Integrity & Timestamp Verification
- `data/MANIFEST.sha256` is timestamped against both **DigiCert RFC 3161 TSA** (`data/MANIFEST.sha256.tsr`) and **3 Bitcoin OpenTimestamps calendars** (`data/MANIFEST.sha256.ots`).
- Verify locally or in CI:
  ```bash
  sha256sum -c data/MANIFEST.sha256
  sha256sum -c MANIFEST.sha256
  python scripts/stamp_timestamps.py --verify --negative-test
  ```

## Deployment & Rollback
- **Interactive Site:** Deployed automatically from `docs/site/` on every push to `main` via `.github/workflows/pages.yml`.
- **Artifact Rollback:** Run `just rollback v1.0.0` (restores frozen `dist/`, `data/`, and `MANIFEST.sha256` from tag `v1.0.0`).
