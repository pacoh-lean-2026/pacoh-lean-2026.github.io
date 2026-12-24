# Functional Programming and Theorem Proving in Lean 4

**[Open the course website](https://pacoh-lean-2026.github.io/)**

[Alternate course address](https://hongseok-yang.github.io/pacoh-lean-2026/)

Leni Aniva taught this course at the [2026 KIAS PACOH Winter School](https://symposia.kias.re.kr/pacoh-winter-school-2026), December 14–18, 2026.

The course website links to slides, Lean handouts, exercises, and readings. Start with the [introductory slides](https://pacoh-lean-2026.github.io/lecture/introduction/) or [the first handout](https://pacoh-lean-2026.github.io/lecture/introduction/handout.lean). Use the arrow keys to move through a slide deck. The reader icon next to each lecture opens a printable version.

## About this copy

This site is adapted from [Leni Aniva’s course website](https://perfect-math-class.leni.sh/). The original website and this adaptation are licensed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Third-party components retain their own notices.

This copy identifies the school and instructor, displays the scheduled dates consistently across time zones, and adjusts slide links and graphics for GitHub Pages. The Lean files are unchanged.

## Maintaining the site

This repository publishes [pacoh-lean-2026.github.io](https://pacoh-lean-2026.github.io/). The [original GitHub repository](https://github.com/hongseok-yang/pacoh-lean-2026) serves the alternate address independently. Changes to one repository do not propagate to the other.

The `docs/` directory contains the contents of `build/` from the supplied static export, with the adjustments above. The editable SvelteKit project was not included. No build step is needed.

1. Edit an exercise in `docs/assignment/` or a handout in `docs/lecture/<topic>/`. For slide or layout changes, obtain a new export from the course author. When replacing the export, keep `docs/index.html` at the top level and recheck the project paths and dates.
2. From the repository root, run `python3 -m http.server 8000 --bind 127.0.0.1 --directory docs`. Open [the local preview](http://127.0.0.1:8000/), test the changed files, and stop the server with Ctrl+C.
3. Review `git status`, stage the intended files with `git add`, commit, and push to `main`. The [Pages settings](https://github.com/pacoh-lean-2026/pacoh-lean-2026.github.io/settings/pages) use **Deploy from a branch** with **main** and **/docs**. Keep the empty `docs/.nojekyll` file so the `_app/` directory is published.
4. Check the [deployment](https://github.com/pacoh-lean-2026/pacoh-lean-2026.github.io/actions) and open the published page. Test a slide deck, its print view, and a Lean file.
