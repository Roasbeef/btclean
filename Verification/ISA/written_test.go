package main

import (
	"bytes"
	"debug/elf"
	"testing"
)

func TestParseWritten(t *testing.T) {
	const source = `
/-- The address. -/
def coreRV64StepBase : BitVec 64 := 0x10b0

/-- The bytes. -/
def coreRV64Step : Array (BitVec 8) := #[
    0x01, 0x02,
    0xff]
`
	w, err := parseWritten(source)
	if err != nil {
		t.Fatal(err)
	}
	if w.address["coreRV64StepBase"] != 0x10b0 || string(w.body["coreRV64Step"]) != "\x01\x02\xff" {
		t.Fatalf("read %v", w)
	}
	for name, extra := range map[string]string{
		"bytes without an address": "\ndef coreRV64Other : Array (BitVec 8) := #[0x01]\n",
		"a value above one byte":   "\ndef coreRV64StepBase : Array (BitVec 8) := #[0x101]\n",
		"a private definition":     "\nprivate def coreRV64Slot : BitVec 64 := 0x1000\n",
		"an unknown layout":        "\ndef coreRV64Slot : BitVec 64 := 4096\n",
	} {
		if _, err := parseWritten(source + extra); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}

func TestCheckWritten(t *testing.T) {
	body := []byte{1, 2, 3, 4}
	f := &elf.File{Progs: []*elf.Prog{{
		ProgHeader: elf.ProgHeader{Type: elf.PT_LOAD, Vaddr: 0x1000, Filesz: 4, Memsz: 8},
		ReaderAt:   bytes.NewReader(body),
	}}}
	core := target{name: "coreRV64", machine: elf.EM_RISCV}
	check := func(addr uint64, body []byte) error {
		_, err := core.checkWritten(f, nil, written{
			map[string]uint64{"coreRV64NumberHandlersBase": addr},
			map[string][]byte{"coreRV64NumberHandlers": body},
		})
		return err
	}
	if err := check(0x1001, body[1:3]); err != nil {
		t.Fatal(err)
	}
	if check(0x1000, body[1:3]) == nil {
		t.Error("accepted bytes from another address")
	}
	if check(0x1003, []byte{4, 0}) == nil {
		t.Error("accepted bytes behind the end of the file")
	}
	if _, err := core.checkWritten(f, nil, written{
		map[string]uint64{"coreRV64StepBase": 0x1000}, nil}); err == nil {
		t.Error("accepted an address without anything to compare")
	}
	if _, err := core.checkWritten(f, nil, written{
		map[string]uint64{"coreRV64StepBase": 0x1000},
		map[string][]byte{"coreRV64Step": body}}); err == nil {
		t.Error("accepted bytes with an unknown name")
	}

	table := []elf.Symbol{{Name: writtenSymbols["VectorCopyBase"], Value: 0x1000, Size: 4,
		Info: byte(elf.STT_FUNC), Section: 1}}
	vector := func(addr uint64, body []byte) error {
		_, err := core.checkWritten(f, table, written{
			map[string]uint64{"coreRV64VectorCopyBase": addr},
			map[string][]byte{"coreRV64VectorCopy": body},
		})
		return err
	}
	if err := vector(0x1000, body); err != nil {
		t.Fatal(err)
	}
	if vector(0x1000, body[:3]) == nil {
		t.Error("accepted a part of a function")
	}
	if vector(0x1001, body[1:]) == nil {
		t.Error("accepted another address than the symbol")
	}
}
