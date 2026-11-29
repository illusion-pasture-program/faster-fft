# Where to send this

Checked on 2026-11-28 from the venues' own pages unless marked otherwise. Re-check every
date and rule before acting; this file will go stale.

## Recommended route

1. **Courtesy notes first** (they also serve as a sanity check and as an arXiv endorsement
   request):
   - Jacob Sussman, whose 20-operation circuit the result rests on: open an issue at
     https://github.com/jacobalansussman/wht-fewer-operations (the repo asks for issues).
   - Steven G. Johnson (MIT): https://math.mit.edu/~stevenj/
   - Josh Alman (Columbia): https://joshalman.com/contact/
   - Optional: Igor Sergeev (https://igorssergeev.github.io/), who has already examined the
     disputed Zheng–Li–Li counts.
2. **arXiv**, primary cs.DS, cross-list eess.SP and cs.LO.
3. **Journal or conference**, one of:
   - **IEEE Transactions on Signal Processing**, regular paper. Johnson–Frigo and
     Zheng–Li–Li both appeared there.
   - **ITP 2027** (Interactive Theorem Proving), centred on the Lean proof.
     Abstract 8 Feb 2027, paper 15 Feb 2027; Glasgow, 3–6 Aug 2027.

## Facts that constrain the choice

**arXiv**
- Since 21 Jan 2026 an unaffiliated first-time submitter needs a personal endorsement in
  each domain (cs, eess, math are separate). Start a submission, get the endorsement code,
  send it to one established author. https://info.arxiv.org/help/endorsement.html
- Significant AI use must be reported in the paper; AI tools cannot be authors; each author
  takes full responsibility. https://info.arxiv.org/help/moderation/index.html
- Reported in the press (not verified on arXiv's site): since May 2026, unchecked AI output
  such as invented references can bring a one-year ban. **Every reference in the draft must
  be checked by a person against the source before submission.**

**IEEE**
- Signal Processing Letters: 4 pages + 1 for references; may reject without review a
  "straightforward combination of established methods". Risky fit.
- Trans. Signal Processing: regular paper, 13 pages at submission; $220 per page beyond 10;
  no general short-correspondence type any more. Open access optional (about $2,800–2,995).
- AI-generated text, figures and code must be disclosed in the acknowledgments, naming the
  system, the sections and the level of use.

**Formal-methods venues**
- ITP 2027: regular 16 pages or short 6 pages, LIPIcs, double-blind, anonymised
  formalization expected. AI may be used for the formalization if disclosed as methodology,
  but papers "may not include substantial AI-generated text". **The current draft's prose
  was written by an AI and would have to be rewritten by the author for ITP.**
- CPP 2027: deadline (10 Sep 2026) has passed. CPP 2028 would be around Sep 2027.
- Annals of Formalized Mathematics: AI-assisted formalizations of known results are out of
  scope unless they give new insight; fit unclear.

**Algorithms venues**
- SOSA 2027 deadline passed (Aug 2026); SOSA 2028 not announced.
- Information Processing Letters, Journal of Complexity, ACM TOMS: pages could not be
  read; fit is from memory only.

## Before submitting anything

- [ ] Put the real author name and affiliation in `fft-opcount.tex`.
- [ ] Complete the AI-use paragraph truthfully (what you personally reviewed).
- [x] References checked mechanically on 2026-11-28: all 12 journal/conference entries
      found in Crossref with matching authors, title, venue, volume and pages (DOIs now in
      the bibliography); both arXiv numbers resolve to the stated papers; the two GitHub
      references exist with the stated titles and dates. Not confirmed by a registry:
      the end page and "vol. 33" of Yavne 1968 (Crossref lists only the start page, 115);
      the LNCS volume numbers 4851 and 12699; Crossref dates Sergeev's paper 2016 although
      volume 53(3) is the 2017 issue. That a paper exists does not show it says what we
      cite it for; that still needs a human read.
- [ ] Re-derive the Zheng–Li–Li totals from their paper yourself, or state that they were
      computed by the AI from the paper's recurrences.
- [ ] Read the Lean statements `fft64_cost`, `fft64_correct`, `dft`, `RProg.cost`,
      `ROp.eval` yourself; they are about 40 lines in total.
- [ ] Decide whether to offer co-authorship or only acknowledgement to the author of the
      20-operation circuit.
- [ ] Close the open items of the literature check listed in `docs/results.md`.
