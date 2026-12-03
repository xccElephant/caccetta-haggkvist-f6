# Exact-Rational Order-6 Flag Algebra Certificates for the Caccetta-Haggkvist Conjecture (`0.3385` CKLS / `0.3387` Pure CSS)

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Zenodo DOI:** [`doi:10.5281/zenodo.24792731`](https://doi.org/10.5281/zenodo.24792731) (Concept DOI: [`10.5281/zenodo.24792730`](https://doi.org/10.5281/zenodo.24792730))  
**Preprint:** [`aiXiv:2612.01073`](https://aixiv.online/abs/2612.01073) · [`paper/caccetta_haggkvist_f6.pdf`](paper/caccetta_haggkvist_f6.pdf) ([LaTeX source](paper/caccetta_haggkvist_f6.tex))  
**Archival Release:** [`v1.0.0`](https://github.com/xccElephant/caccetta-haggkvist-f6/releases/tag/v1.0.0) · [Zenodo Record `24792731`](https://zenodo.org/records/24792731)

This repository archives two self-contained, exact-rational, globally affine monotone flag algebra certificates on the full order-6 triangle-free oriented-graph basis $\mathcal{F}_6$ ($6{,}583$ unlabeled graphs), together with two independent zero-dependency pure-Python exact verifiers and an adversarial audit suite.

## Main Certified Theorems (Valid for All Finite $n \ge 1$)

Let $D$ be any finite simple oriented graph (no loops, parallel arcs, or directed 2-cycles) on $n \ge 1$ vertices with minimum out-degree $\delta^+(D)$.

1. **Theorem 1 (CKLS 2015 feedback-arc-set premise, $\beta = \frac{1077}{1250} = 0.8616$):**  
   If $\delta^+(D) \ge \frac{677}{2000}\,n = \mathbf{0.3385}\,n$, then $D$ contains a directed triangle $C_3$.  
   *Finite-order corollary:* Implies the exact Caccetta-Haggkvist triangle conjecture ($\delta^+(D) \ge \lceil n/3 \rceil \implies C_3$) for all $n \equiv 1 \pmod 3$ with **$n \le 127$** and all $n \equiv 2 \pmod 3$ with **$n \le 62$**.

2. **Theorem 2 (Pure CSS 2008 feedback-arc-set premise, $\beta = 1$):**  
   If $\delta^+(D) \ge \frac{3387}{10000}\,n = \mathbf{0.3387}\,n$, then $D$ contains a directed triangle $C_3$.  
   *Finite-order corollary:* Implies the exact Caccetta-Haggkvist triangle conjecture for all $n \equiv 1 \pmod 3$ with **$n \le 124$** and all $n \equiv 2 \pmod 3$ with **$n \le 62$**.

Both certificates establish strict global affine monotonicity ($F(c^*, H) < 0$, $F'(c^*, H) < 0$, and $F''(c, H) \equiv 0$ across all $6{,}583$ basis graphs $H \in \mathcal{F}_6$), ruling out every $c_0 \ge c^*$ directly without interval bootstrapping from earlier upper bounds (such as Hladky-Kral'-Norin 2017, `0.3465`).

## 25-Second Zero-Dependency Verification

Requires only Python 3 (standard library `fractions.Fraction`; zero third-party packages):

```bash
sha256sum -c SHA256SUMS.txt
python3 verify_f6_exact.py cert_f6_monotone_ckls_0.3385.json.gz cert_f6_monotone_css_0.3387.json.gz
```

To run the completely independent, zero-shared-code referee audit suite:

```bash
# Independent 2D-matrix verifier with blind Schur-complement LDL^T + Sylvester PD (~25s)
python3 independent_audit/independent_f6_audit_verifier.py

# Direct finite-digraph factor-of-2 & M_{5->6} lift-scaling audit on all 242 cones (~1.6s)
python3 independent_audit/test_f6_factor2_and_cones.py

# Optional: 17-graphon individual-constraint exact stress test (~62s)
python3 independent_audit/adversarial_f6_stress_test.py
```

## Archive Contents and SHA-256 Checksums

| File | Size | Description | SHA-256 |
| --- | :---: | --- | --- |
| `cert_f6_monotone_ckls_0.3385.json.gz` | 295.3 KB | Theorem 1 exact integer Cholesky certificate ($c^* = 677/2000$, $\beta = 1077/1250$) | `35a64c128c5b86588e79cc19e5402bf845b8f9cc0513e2128da04273b5a90106` |
| `cert_f6_monotone_css_0.3387.json.gz` | 278.6 KB | Theorem 2 exact integer Cholesky certificate ($c^* = 3387/10000$, $\beta = 1$) | `8aa4f9764e6f0233e728aff9900c9e261a944b6c189abc26fd9b959b8a55f5bc` |
| `f6_basis_graphs.json.gz` | 39.4 KB | Self-describing basis tables ($\mathcal{F}_6$, $\mathcal{F}_5$, $\mathcal{F}_4$, $\mathcal{F}_3$, and 52 rooted bases) | `6ae33dffdedb2f21d28abc1be6a9cbde1daa0b4c0025854c44a5de848a796967` |
| `verify_f6_exact.py` | 54 KB | Primary standalone pure-Python exact-rational verifier | `770efdfb207457b45c9924a1325b7fd24e27c8b090e7c1420b0c08d89d9ed454` |
| `SHA256SUMS.txt` | 0.4 KB | SHA-256 manifest for the four core artifacts above | - |
| `independent_audit/independent_f6_audit_verifier.py` | 45.3 KB | Zero-shared-code referee verifier (blind Schur $LDL^T$ + Sylvester PD on 43/43 blocks) | - |
| `independent_audit/test_f6_factor2_and_cones.py` | 12.9 KB | Direct finite-digraph factor-of-2 and lift-scaling verification across all 242 cones | - |
| `independent_audit/adversarial_f6_stress_test.py` | 46.6 KB | 17-graphon individual-constraint exact stress-test battery | - |
| `paper/caccetta_haggkvist_f6.tex` | 64.0 KB | Publication-grade LaTeX manuscript | - |
| `paper/caccetta_haggkvist_f6.pdf` | 482.9 KB | Compiled 15-page PDF preprint | - |

### Note on Cosmetic Comment in `verify_f6_exact.py`

In `verify_f6_exact.py` (lines 12 and 720), a docstring comment refers to `34 main F_6 SOS + 1 F_5 lambda SOS + 7 Volec F_6 WSOS = 42 blocks`. In fact, both certificates contain and both verifiers check **35** main $\mathcal{F}_6$ SOS blocks (`e33`, `beta44`, `ne44`, and all 32 order-4 types `t4_0..t4_31`) plus `1` $\mathcal{F}_5$ $\lambda$-block plus `7` Volec WSOS blocks = **43 PSD blocks total**. `verify_f6_exact.py` is preserved verbatim without modification so its SHA-256 digest matches `SHA256SUMS.txt` identically; `independent_audit/independent_f6_audit_verifier.py` explicitly prints `43/43`.

## Methodology and AI-Assistance Disclosure

AI-assisted coding and mathematical reasoning tools assisted with the flag-algebra semidefinite programming search, solver engineering, software implementation, and adversarial auditing. In accordance with rigorous standards for computer-assisted proofs, the theorems do not rely on any AI tool or numerical solver: every claim rests solely on standard published lemmas (Razborov 2007, Chudnovsky-Seymour-Sullivan 2008, Chen-Karson-Liu-Shen 2015, Hladky-Kral'-Norin 2017) and the self-contained exact-rational certificates verified with zero numerical tolerance by pure-Python rational arithmetic.

## Citation

```bibtex
@misc{xiang2026caccettaf6,
  author       = {Xiang, Chucheng},
  title        = {Improved Out-Degree Density Thresholds for the Caccetta--H\"aggkvist Conjecture via Exact-Rational Order-6 Flag Algebra Certificates},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24792731},
  url          = {https://doi.org/10.5281/zenodo.24792731},
  note         = {Concept DOI: 10.5281/zenodo.24792730; aiXiv:2612.01073 (\url{https://aixiv.online/abs/2612.01073}); code and certificates at \url{https://github.com/xccElephant/caccetta-haggkvist-f6/releases/tag/v1.0.0}}
}
```

## License

- **Code** (`*.py`, `.github/`): [MIT License](LICENSE).
- **Manuscript and certificate datasets** (`paper/`, `*.json.gz`, `SHA256SUMS.txt`): [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) (see [LICENSE](LICENSE)).
