# YAML Configuration Schemas

This directory contains JSON Schema files that define and validate the structure of YAML configuration files used in the Lean Kernel Arena.

## Schema Files

### test.json
Validates test configuration files in the `tests/` directory.

**Supported test patterns:**
1. **Git repository with run command** - Clone a repo and run a custom command
   - Required: `url`, `run`, `language`
   - Optional: `ref`, `rev`, `pre-build`, `outcome`
   
2. **Git repository with module export** - Clone a repo and export a Lean module
   - Required: `url`, `module`
   - Optional: `ref`, `rev`, `pre-build`, `outcome`
   
3. **Static file** - Use an existing file as test data
   - Required: `file`
   - Optional: `outcome`
   
4. **Local directory with run command** - Use local directory and run command
   - Required: `dir`, `run`, `language`
   - Optional: `pre-build`, `outcome`
   
5. **Local directory with module export** - Use local directory and export module
   - Required: `dir`, `module`
   - Optional: `pre-build`, `outcome`

### checker.json
Validates checker configuration files in the `checkers/` directory.

**Supported checker patterns:**
1. **Git repository checker** - Clone a repo and build/run checker
   - Required: `url`, `run`, `language`
   - Optional: `version`, `ref`, `rev`, `build`
   - If `version` is omitted but both `ref` and `rev` are present, the arena will display the version as `ref (rev7)` where `rev7` is the last 7 characters of `rev`.
   
2. **Local directory checker** - Use local directory source
   - Required: `dir`, `run`, `language`
   - Optional: `version`, `build`
   
3. **Simple checker** - Just a run command, optionally with build step
   - Required: `run`, `language`
   - Optional: `version`, `build`

## Field Definitions

### Common Fields
- `description`: Multi-line description (supports Pandoc Markdown, optional)
- `url`: Git repository URL (must be valid URI)
- `ref`: Git branch or tag name
- `rev`: Git commit hash (7-40 hex characters, or the full 64 for a SHA-256 repository)
- `dir`: Local directory path (relative to project root for tests, relative to `checkers/` for checkers)
- `version`: Version identifier string. If omitted for a checker and both `ref` and `rev` are present, the arena derives it as `ref (rev7)` where `rev7` is the last 7 characters of `rev`.

### Test-Specific Fields
- `file`: Static file path relative to project root
- `module`: Lean module name to export using lean4export (the toolchain's bundled `leanexport` where available)
- `run`: Shell command to generate test data (`$OUT` variable available)
- `pre-build`: Command to run before building (e.g., `lake exe cache get`)
- `outcome`: Expected test result (`"accept"`, `"reject"`, or `"either"`). Use `"either"` for tests where it is not (yet) settled whether a checker should accept or reject; both behaviours count as acceptable, and the test is excluded from the completeness and soundness columns.
- `timeout`: Time limit in seconds for running a checker on this test (optional). A checker that exceeds it is killed and recorded with status `timeout`, which is scored like an error (i.e. as declined). For `multiple` tests, the limit applies to each generated subtest individually. The `set-timeouts.py` script derives these limits from the official checker's wall times on the live site.

### Checker-Specific Fields
- `language`: The (dominant) implementation language, one of the identifiers listed in `checker.json` (e.g. `lean`, `rust`, `haskell`, `x86`). The website shows its logo next to the checker. A new language also needs an entry in `LANGUAGES` in `lka.py` and a logo in `templates/static/lang/`.
- `build`: Shell command to build the checker (optional - only needed if compilation is required)
- `run`: Shell command to run the checker (`$IN` variable points to input file)

## Validation

Schema validation is automatically performed when loading YAML files. Validation errors will show:
- The file path with the error
- The specific field path where validation failed
- A description of what was expected vs. what was found

## JSON Schema Standard

These schemas use JSON Schema Draft 07 specification. They can be used with any JSON Schema validator, not just the Python implementation in this project.

**Useful tools for schema development:**
- [JSON Schema validator online](https://www.jsonschemavalidator.net/)
- [JSON Schema documentation](https://json-schema.org/)
- VS Code JSON Schema extension for syntax highlighting and validation