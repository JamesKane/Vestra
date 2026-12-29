# Vestra for Zed

Highlighting, bracket matching, indentation and an outline from the grammar in
[`../tree-sitter-vestra`](../tree-sitter-vestra), and formatting and diagnostics
from `vestra-lsp`.

1. Build the server: `cd compiler && swift build -c release --product vestra-lsp`.
2. In Zed, run `zed: install dev extension` and choose this folder. Zed needs
   Rust installed through `rustup`.
3. Point Zed at the server in `settings.json`, unless it is on the `PATH`:

```json
"lsp": {
  "vestra-lsp": {
    "binary": { "path": "/path/to/Vestra2/compiler/.build/release/vestra-lsp" }
  }
}
```

After a change to the grammar, run `tree-sitter generate` in its folder, commit,
put that commit in `extension.toml` as `rev`, and rebuild the extension.
