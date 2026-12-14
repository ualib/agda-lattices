<!-- File: RELEASING.md -->

# Releasing the library

How a version of the library is cut, from a merged `main` to a tag, a GitHub
release and a DOI.  The README's section on releases says how versions are
numbered; [`CHANGELOG.md`](CHANGELOG.md) records each one.  The modules are
written here, by pull requests ([`CONTRIBUTING.md`](CONTRIBUTING.md)), so a
release adds no module of its own: it names what `main` holds and tags it.

## 1.  What is pending

From a checkout with the tags fetched, the modules that `main` added,
changed, renamed or removed since the last release are the following:

    git fetch origin --tags
    LAST=$(git describe --tags --abbrev=0 origin/main)
    git diff --name-status --find-renames "$LAST" origin/main -- src

Each line is `A` (added), `M` (changed), `R` (renamed, with both paths) or
`D` (removed), then the path; the module's name is its path under `src/`,
dots for slashes, without `.lagda.md`.  Nothing listed means nothing to
release.  Choose the version by the README's rule: before `v1.0.0`, a new
minor version adds modules or statements or changes the type of a
statement, and a new patch version changes only prose, or proofs that keep
every type.

## 2.  The branch

    git switch -c release-vX.Y.Z origin/main

Make one commit for each of the following, as they apply:

1.  **The changelog**.  A section `## vX.Y.Z (YYYY-MM-DD)` at the top of
    `CHANGELOG.md`: "Since vA.B.C.", a paragraph on what the release
    brings, then the modules it added, changed and removed (from Section 1),
    each with the pull request that made it and, for a contribution, its
    author.
2.  **The module lists**.  The new modules in the README's "The modules"
    and on the site's front page, `docs/index.md`.
3.  **The generated files**.  `make gen-links` (the reference links of the
    modules, `docs/_links.md`) and `make corpus-stats` (the landing page's
    figures).
4.  **The citation file**.  In `CITATION.cff`, `version: "vX.Y.Z"`,
    `date-released`, and the abstract if the release changes what it says.
    Check the file with `nix run nixpkgs#cffconvert -- --validate`.

Then run the checks that CI runs, as `CONTRIBUTING.md` lists them:
`nix develop --command make check`, the static checks, and the site
(`make site-full site-check`).

## 3.  The pull request

Open `release-vX.Y.Z` against `main`, titled `Release vX.Y.Z`, with the
changelog's section as its body.  Once CI passes and it is reviewed, the
maintainer merges it with a merge commit.

## 4.  The tag and the GitHub release

Tag the merge commit, push the tag, and publish the release from it, named
`agda-lattices vX.Y.Z`, with the changelog's section as its notes:

    git fetch origin
    git tag vX.Y.Z <the merge commit>
    git push origin vX.Y.Z
    gh release create vX.Y.Z --title "agda-lattices vX.Y.Z" --notes-file <notes>

GitHub renders each newline of a release's notes as a line break, so the
notes file holds the section with each paragraph and each list item on one
line.

## 5.  The DOI

Zenodo archives each GitHub release and mints a version DOI for it, beside
the concept DOI that names every version.  Record the version DOI in
`CITATION.cff`, under `identifiers`, after the earlier versions' and with the
concept DOI still first (`cffconvert` takes the first DOI listed there), by
a pull request of its own, as pull request #25 did for `v0.3.0`.

## 6.  After the release

A project that pins the library (a Nix flake input
`github:ualib/agda-lattices/vX.Y.Z`, say) moves its pin to the new tag and
checks against it; the library's own pin of the Agda Universal Algebra
Library moves by an ordinary pull request.
