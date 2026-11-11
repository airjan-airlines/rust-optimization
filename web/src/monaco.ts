// Bundle Monaco locally (no CDN) with only the base editor worker; Rust highlighting comes
// from Monaco's built-in basic languages.
import * as monaco from "monaco-editor";
import EditorWorker from "monaco-editor/editor/editor.worker?worker";
import { loader } from "@monaco-editor/react";

self.MonacoEnvironment = { getWorker: () => new EditorWorker() };
loader.config({ monaco });

monaco.editor.defineTheme("vlab", {
  base: "vs-dark",
  inherit: true,
  rules: [
    { token: "comment", foreground: "6b7486", fontStyle: "italic" },
    { token: "keyword", foreground: "c4b5fd" },
    { token: "number", foreground: "fbbf24" },
    { token: "string", foreground: "86efac" },
    { token: "type", foreground: "7dd3fc" },
  ],
  colors: {
    "editor.background": "#0d1016",
    "editor.lineHighlightBackground": "#151a23",
    "editorLineNumber.foreground": "#3b4456",
    "editorLineNumber.activeForeground": "#a9b1c1",
    "editorGutter.background": "#0d1016",
    "diffEditor.insertedTextBackground": "#10b98126",
    "diffEditor.removedTextBackground": "#f43f5e26",
    "diffEditor.insertedLineBackground": "#10b98112",
    "diffEditor.removedLineBackground": "#f43f5e12",
    "scrollbarSlider.background": "#2e364680",
  },
});

export { monaco };
