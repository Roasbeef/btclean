package main

import (
	"bytes"
	"debug/elf"
	"strings"
	"testing"
)

const reflectedSource = `
/-- The code. -/
def transformCode : CodeNumeral where
  base := 0x1000
  size := 4
  code := hex_bytes%
    "0102"
    "03ff"
`

func TestParseReflected(t *testing.T) {
	addr, body, err := parseReflected(reflectedSource)
	if err != nil {
		t.Fatal(err)
	}
	if addr != 0x1000 || !bytes.Equal(body, []byte{1, 2, 3, 0xff}) {
		t.Fatalf("read %#x and %x", addr, body)
	}
	for name, source := range map[string]string{
		"a missing line":      strings.Replace(reflectedSource, `    "03ff"`+"\n", "", 1),
		"another layout":      strings.Replace(reflectedSource, `    "03ff"`, `  "03ff"`, 1),
		"a second definition": reflectedSource + "\ndef other : Nat := 0\n",
	} {
		if _, _, err := parseReflected(source); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}

func TestCheckReflected(t *testing.T) {
	image := func(body []byte) *elf.File {
		return &elf.File{Progs: []*elf.Prog{{
			ProgHeader: elf.ProgHeader{Type: elf.PT_LOAD, Vaddr: 0x1000, Filesz: 4, Memsz: 4},
			ReaderAt:   bytes.NewReader(body),
		}}}
	}
	core := target{name: "coreRV64", machine: elf.EM_RISCV}
	name := reflectedCode[0]
	table := func(value, size uint64) []elf.Symbol {
		return []elf.Symbol{{Name: name.symbol, Value: value, Size: size,
			Info: byte(elf.STT_FUNC), Section: 1}}
	}
	good := image([]byte{1, 2, 3, 0xff})
	if err := core.checkReflected(good, table(0x1000, 4), name, reflectedSource); err != nil {
		t.Fatal(err)
	}
	if core.checkReflected(image([]byte{1, 2, 3, 4}), table(0x1000, 4), name, reflectedSource) == nil {
		t.Error("accepted other bytes")
	}
	if core.checkReflected(good, table(0x1000, 8), name, reflectedSource) == nil {
		t.Error("accepted a part of the function")
	}
	if core.checkReflected(good, table(0x1002, 4), name, reflectedSource) == nil {
		t.Error("accepted another address")
	}
}

func TestSpecTable(t *testing.T) {
	source := "\ndef small : Array UInt32 := #[\n  0x01020304, 0x0a]\n"
	body, err := specTable(source, "small", 4)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(body, []byte{4, 3, 2, 1, 10, 0, 0, 0}) {
		t.Fatalf("read %x", body)
	}
	body, err = specTable(strings.Replace(source, "UInt32", "Nat", 1), "small", 8)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(body, []byte{4, 3, 2, 1, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0}) {
		t.Fatalf("read %x", body)
	}
	if _, err := specTable(source, "other", 4); err == nil {
		t.Error("accepted a missing table")
	}
	if _, err := specTable(strings.Replace(source, "0x0a", "x", 1), "small", 4); err == nil {
		t.Error("accepted a word that is no number")
	}
}
