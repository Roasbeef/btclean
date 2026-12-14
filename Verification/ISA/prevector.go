package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"log"
)

const (
	prevectorInsert = "_ZN9prevectorILj28EhjiE6insertENS0_8iteratorERKh.isra.0"
	prevectorChange = "_ZN9prevectorILj28EhjiE15change_capacityEj"
)

// On x86-64 malloc has a GLOB_DAT entry in .rela.dyn. The 8-byte
// .plt.got stubs are unrelated to the ordering of that table.
func mallocSlot(relocs []elf.Rela64, symbols []elf.Symbol) (uint64, error) {
	var slot uint64
	for _, rel := range relocs {
		id := elf.R_SYM64(rel.Info)
		if id == 0 {
			continue
		}
		if int(id) > len(symbols) {
			return 0, fmt.Errorf("invalid dynamic symbol index %d", id)
		}
		sym := symbols[id-1]
		if sym.Name != "malloc" {
			continue
		}
		if sym.Section != elf.SHN_UNDEF || sym.Version != "GLIBC_2.2.5" ||
			elf.ST_TYPE(sym.Info) != elf.STT_FUNC ||
			elf.R_TYPE64(rel.Info) != uint32(elf.R_X86_64_GLOB_DAT) ||
			rel.Addend != 0 || rel.Off == 0 || slot != 0 {
			return 0, fmt.Errorf("unexpected malloc relocation at %#x", rel.Off)
		}
		slot = rel.Off
	}
	if slot == 0 {
		return 0, fmt.Errorf("missing malloc relocation")
	}
	return slot, nil
}

// Select the unique indirect jump that addresses the resolved slot.
func gotJump(base, slot uint64, code []byte) (uint64, error) {
	if len(code)%8 != 0 {
		return 0, fmt.Errorf("partial .plt.got entry")
	}
	found := -1
	for i := 0; i < len(code); i += 8 {
		if code[i] != 0xff || code[i+1] != 0x25 {
			continue
		}
		disp := int32(binary.LittleEndian.Uint32(code[i+2:]))
		if base+uint64(i)+6+uint64(disp) != slot {
			continue
		}
		if found >= 0 {
			return 0, fmt.Errorf("duplicate jump to %#x", slot)
		}
		found = i
	}
	if found < 0 {
		return 0, fmt.Errorf("missing jump to %#x", slot)
	}
	return base + uint64(found), nil
}

func (t target) mallocStub(f *elf.File, dst *bytes.Buffer, relocs []elf.Rela64) elf.Symbol {
	if f.Machine != elf.EM_X86_64 {
		return t.libraryStub(f, dst, "malloc", "Malloc")
	}
	regular := relocs[:f.Section(".rela.dyn").Size/24]
	slot := must(mallocSlot(regular, must(f.DynamicSymbols())))
	for i, s := range f.Sections {
		if s.Name != ".plt.got" {
			continue
		}
		if s.Type != elf.SHT_PROGBITS || s.Entsize != 8 || s.Flags&elf.SHF_EXECINSTR == 0 {
			log.Fatalf("%s: unexpected .plt.got layout", t.path)
		}
		addr := must(gotJump(s.Addr, slot, must(s.Data())))
		fmt.Fprintf(dst, "\n/-- Linked address of the dynamic malloc GOT slot. -/\n")
		fmt.Fprintf(dst, "def %sMallocSlot : BitVec 64 := %#x\n", t.name, slot)
		return elf.Symbol{
			Name: "malloc@plt", Section: elf.SectionIndex(i),
			Info: byte(elf.STT_FUNC), Value: addr, Size: 8,
		}
	}
	log.Fatalf("%s: missing .plt.got", t.path)
	return elf.Symbol{}
}
