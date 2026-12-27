# Cryptographic Timestamp Proof — paper_3d-anderson-uniform-disorder-wigner-dyson (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-anderson-uniform-disorder-wigner-dyson (v3)`
- **Proof Package Generated:** `2026-12-27 08:45:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e6b4ce4e22b1faed8e0237809722015fbb25cf912bc791cd35c29b3c1940403b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:45:22 UTC** (signed by DigiCert, serial `0x7506417FE379CB27D43F3CE0E1F0E7C1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf` | 621,651 | `c6577889cbadaa3743c629c48483c9007a67947186aa8868d3396cf56c98856e` |
| `3d_anderson_uniform_disorder_wigner_dyson_v3.tex` | 88,049 | `e181e2b0f035a43f0f77836e5be90515f6fc1432e047142eb5e4736a47fa273c` |
| `3d_anderson_uniform_disorder_wigner_dyson_v3_source.zip` | 33,187 | `7b70ec94aa269e8ccf7766a78c63f353c5795447e4e78cd33674f35f427adf9f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e6b4ce4e22b1faed8e0237809722015fbb25cf912bc791cd35c29b3c1940403b`) at **`2026-12-27 08:45:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf.tsr` certifies `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf` (SHA-256 `c6577889cbadaa3743c629c48483c9007a67947186aa8868d3396cf56c98856e`) at **`2026-12-27 08:45:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e6b4ce4e22b1faed8e0237809722015fbb25cf912bc791cd35c29b3c1940403b`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf.ots` certifies `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf` (SHA-256 `c6577889cbadaa3743c629c48483c9007a67947186aa8868d3396cf56c98856e`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679717
- **GitHub:** https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679717`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf` and `3d_anderson_uniform_disorder_wigner_dyson_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
