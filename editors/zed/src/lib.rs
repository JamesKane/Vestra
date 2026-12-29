//! Highlighting comes from the grammar; this starts `vestra-lsp` for the rest.

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result};

struct Vestra;

impl zed::Extension for Vestra {
    fn new() -> Self {
        Vestra
    }

    fn language_server_command(
        &mut self,
        id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        // `lsp.vestra-lsp.binary` in the settings, or else what is on the PATH.
        let binary = LspSettings::for_worktree(id.as_ref(), worktree)?.binary;
        let command = binary
            .as_ref()
            .and_then(|binary| binary.path.clone())
            .or_else(|| worktree.which("vestra-lsp"))
            .ok_or("`vestra-lsp` is not on the PATH: set `lsp.vestra-lsp.binary.path`")?;
        Ok(zed::Command {
            command,
            args: binary.and_then(|binary| binary.arguments).unwrap_or_default(),
            env: Default::default(),
        })
    }
}

zed::register_extension!(Vestra);
