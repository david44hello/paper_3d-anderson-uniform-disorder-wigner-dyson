# Cryptographic Timestamp Proof — paper_3d-anderson-uniform-disorder-wigner-dyson (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-anderson-uniform-disorder-wigner-dyson (v1)`
- **Proof Package Generated:** `2026-12-20 05:49:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e3a26be29e3b8200f24b9b7fba5be4a7cc4b0464b9947127be3a458965e03b1f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 05:49:06 UTC** (signed by DigiCert, serial `0x1A15984903DFC409E58562DF8FF1DAFC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 05:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 397 | `6495f808a0cfd670547c01430997c6d6a73ed84a6151e03df1d16c5d1dec2aee` |
| `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf` | 522,556 | `27db182c2fe246b558007d66121e7ee18d75a73ed6312bd048b8a7e8bbb8b279` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e3a26be29e3b8200f24b9b7fba5be4a7cc4b0464b9947127be3a458965e03b1f`) at **`2026-12-20 05:49:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf.tsr` certifies `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf` (SHA-256 `27db182c2fe246b558007d66121e7ee18d75a73ed6312bd048b8a7e8bbb8b279`) at **`2026-12-20 05:49:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e3a26be29e3b8200f24b9b7fba5be4a7cc4b0464b9947127be3a458965e03b1f`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf.ots` certifies `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf` (SHA-256 `27db182c2fe246b558007d66121e7ee18d75a73ed6312bd048b8a7e8bbb8b279`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf` and `3d_anderson_uniform_disorder_wigner_dyson_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
