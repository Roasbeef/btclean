package main

import (
	"debug/elf"
	"testing"
)

func TestPrevectorInsertCopies(t *testing.T) {
	for _, tc := range []struct {
		machine elf.Machine
		base    uint64
	}{
		{elf.EM_RISCV, 0x3b96ac},
		{elf.EM_X86_64, 0x517d80},
	} {
		sym := elf.Symbol{Name: prevectorInsert, Value: tc.base}
		if !matchesSymbol(tc.machine, prevectorInsert, sym) {
			t.Fatalf("rejected linked %v insert", tc.machine)
		}
		sym.Value++
		if matchesSymbol(tc.machine, prevectorInsert, sym) {
			t.Fatalf("accepted a different %v insert", tc.machine)
		}
	}
}

func TestMallocSlot(t *testing.T) {
	sym := elf.Symbol{Name: "malloc", Section: elf.SHN_UNDEF,
		Info: byte(elf.STT_FUNC), Version: "GLIBC_2.2.5"}
	rel := elf.Rela64{Off: 0xfbfa80, Info: elf.R_INFO(1, uint32(elf.R_X86_64_GLOB_DAT))}
	got, err := mallocSlot([]elf.Rela64{{}, rel}, []elf.Symbol{sym})
	if err != nil || got != rel.Off {
		t.Fatalf("got %#x, %v", got, err)
	}
	for _, tc := range []struct {
		name string
		edit func(*elf.Symbol, *elf.Rela64)
	}{
		{"name", func(s *elf.Symbol, _ *elf.Rela64) { s.Name = "free" }},
		{"defined", func(s *elf.Symbol, _ *elf.Rela64) { s.Section = 2 }},
		{"version", func(s *elf.Symbol, _ *elf.Rela64) { s.Version = "GLIBC_2.27" }},
		{"type", func(s *elf.Symbol, _ *elf.Rela64) { s.Info = byte(elf.STT_OBJECT) }},
		{"index", func(_ *elf.Symbol, r *elf.Rela64) { r.Info = elf.R_INFO(2, uint32(elf.R_X86_64_GLOB_DAT)) }},
		{"kind", func(_ *elf.Symbol, r *elf.Rela64) { r.Info = elf.R_INFO(1, uint32(elf.R_X86_64_JMP_SLOT)) }},
		{"addend", func(_ *elf.Symbol, r *elf.Rela64) { r.Addend = 1 }},
	} {
		s, r := sym, rel
		tc.edit(&s, &r)
		if _, err := mallocSlot([]elf.Rela64{r}, []elf.Symbol{s}); err == nil {
			t.Fatalf("accepted wrong malloc %s", tc.name)
		}
	}
	if _, err := mallocSlot([]elf.Rela64{rel, rel}, []elf.Symbol{sym}); err == nil {
		t.Fatal("accepted two malloc relocations")
	}
}

func TestGotJump(t *testing.T) {
	// The second entry uses a signed displacement back to the same slot.
	first := []byte{0xff, 0x25, 2, 0, 0, 0, 0x66, 0x90}
	second := []byte{0xff, 0x25, 0xfa, 0xff, 0xff, 0xff, 0x66, 0x90}
	const slot = 0x1008
	for _, tc := range []struct {
		base uint64
		code []byte
	}{
		{0x1000, first}, {0x1008, second},
	} {
		if got, err := gotJump(tc.base, slot, tc.code); err != nil || got != tc.base {
			t.Fatalf("got %#x, %v", got, err)
		}
	}
	for _, bad := range [][]byte{
		first[:7], append(first, second...), {0xff, 0x15, 2, 0, 0, 0, 0x66, 0x90},
		{0xff, 0x25, 1, 0, 0, 0, 0x66, 0x90},
	} {
		if _, err := gotJump(0x1000, slot, bad); err == nil {
			t.Fatalf("accepted %x", bad)
		}
	}
}
