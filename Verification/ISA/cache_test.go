package main

import (
	"debug/elf"
	"testing"
)

func TestImportSlot(t *testing.T) {
	const name = "pthread_rwlock_rdlock"
	symbols := []elf.Symbol{{Name: name, Version: "GLIBC_2.27", Info: byte(elf.STT_FUNC)}}
	rel := elf.Rela64{Off: 0xd06538, Info: elf.R_INFO(1, uint32(elf.R_RISCV_64))}
	jump := elf.Rela64{Off: 0xd03d68, Info: elf.R_INFO(1, uint32(elf.R_RISCV_JUMP_SLOT))}

	slot, err := importSlot(elf.EM_RISCV, name, []elf.Rela64{jump, rel}, symbols)
	if err != nil || slot != rel.Off {
		t.Fatalf("got %#x, %v", slot, err)
	}

	addend := rel
	addend.Addend = 8
	outside := rel
	outside.Info = elf.R_INFO(2, uint32(elf.R_RISCV_64))
	defined := []elf.Symbol{symbols[0]}
	defined[0].Section = 1
	for _, c := range []struct {
		what    string
		relocs  []elf.Rela64
		symbols []elf.Symbol
	}{
		{"missing", []elf.Rela64{jump}, symbols},
		{"duplicate", []elf.Rela64{rel, rel}, symbols},
		{"addend", []elf.Rela64{addend}, symbols},
		{"symbol index", []elf.Rela64{outside}, symbols},
		{"defined symbol", []elf.Rela64{rel}, defined},
	} {
		if _, err := importSlot(elf.EM_RISCV, name, c.relocs, c.symbols); err == nil {
			t.Errorf("%s: no error", c.what)
		}
	}
}
