package main

import (
	"bytes"
	"debug/elf"
	"testing"
)

func TestCheckerAddends(t *testing.T) {
	const base, method = 0x1000, 0x3000
	for machine, kind := range map[elf.Machine]uint64{
		elf.EM_RISCV:  uint64(elf.R_RISCV_RELATIVE),
		elf.EM_X86_64: uint64(elf.R_X86_64_RELATIVE),
	} {
		var rows [9]elf.Rela64
		for i := range rows {
			rows[i] = elf.Rela64{
				Off: base + 8*uint64(i+1), Info: kind, Addend: method + int64(i-1)*8,
			}
		}
		got, err := checkerAddends(machine, base, method, method+48, rows[:])
		if err != nil || got[0] != method-8 || got[1] != method || got[8] != method+56 {
			t.Fatalf("%s: wrong checker addends %x, %v", machine, got, err)
		}
		invalid := func(reason string, relocs []elf.Rela64) {
			t.Helper()
			if _, err := checkerAddends(machine, base, method, method+48, relocs); err == nil {
				t.Errorf("%s: accepted %s", machine, reason)
			}
		}
		invalid("missing final method", rows[:8])
		invalid("duplicate first method", append(rows[:], rows[1]))
		invalid("relocation of the offset to top", append(rows[:], elf.Rela64{Off: base, Info: kind, Addend: method}))
		invalid("partial overlap", append(rows[:], elf.Rela64{Off: base - 1, Info: kind, Addend: method}))
		bad := rows
		bad[1].Info |= 1 << 32
		invalid("symbol-dependent relocation", bad[:])
		bad = rows
		bad[1].Info++
		invalid("wrong relocation type", bad[:])
		bad = rows
		bad[1].Addend++
		invalid("wrong checker implementation", bad[:])
		bad = rows
		bad[7].Addend++
		invalid("wrong verification method", bad[:])
	}
}

func TestSignatureDataExtent(t *testing.T) {
	raw := make([]byte, 208)
	p := &elf.Prog{ProgHeader: elf.ProgHeader{
		Type: elf.PT_LOAD, Flags: elf.PF_R | elf.PF_W, Vaddr: 0x1000, Filesz: 208, Memsz: 208,
	}}
	sec := &elf.Section{SectionHeader: elf.SectionHeader{
		Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_WRITE, Addr: 0x1000, Size: 208,
	}}
	f := &elf.File{Progs: []*elf.Prog{p}, Sections: []*elf.Section{nil, sec}}
	for name, size := range map[string]uint64{
		errECDSAParse: 16, "ECDSAParseError": 16, transactionCheckerVTable: 80, errorStringITab: 32,
		coreSecpContextSlot: 8, coreSecpContext: 208, coreLegacyOneSlot: 8, coreLegacyOne: 32,
		coreContextGOT: 8,
		writerAssert:   24, writerITab: 32, hashITab: 64,
	} {
		sec.Name = ""
		if name == coreLegacyOne {
			sec.Name = ".rodata"
		}
		if name == errorStringITab || name == coreLegacyOne || name == writerITab || name == hashITab {
			p.Flags = elf.PF_R
			sec.Flags = elf.SHF_ALLOC
		} else {
			p.Flags = elf.PF_R | elf.PF_W
			sec.Flags = elf.SHF_ALLOC | elf.SHF_WRITE
		}
		object := elf.Symbol{Name: name, Info: byte(elf.STT_OBJECT), Section: 1, Value: 0x1000, Size: size}
		body, err := extract(f, raw, object)
		if err != nil || !bytes.Equal(body, raw[:size]) {
			t.Fatalf("%s: wrong bytes %x, %v", name, body, err)
		}
		object.Size--
		if _, err := extract(f, raw, object); err == nil {
			t.Errorf("%s: short descriptor", name)
		}
		object.Size++
		p.Filesz = size - 1
		if _, err := extract(f, raw, object); err == nil {
			t.Errorf("%s: missing file bytes", name)
		}
		p.Filesz = 208
	}
}

func TestContextTarget(t *testing.T) {
	const slot, object = 0x2000, 0x1000
	for machine, kind := range map[elf.Machine]uint64{
		elf.EM_RISCV: uint64(elf.R_RISCV_RELATIVE), elf.EM_X86_64: uint64(elf.R_X86_64_RELATIVE),
	} {
		row := elf.Rela64{Off: slot, Info: kind, Addend: object}
		if got, err := relativeTarget(machine, slot, object, []elf.Rela64{row}); err != nil || got != object {
			t.Fatalf("%s: context target %#x, %v", machine, got, err)
		}
		for name, rows := range map[string][]elf.Rela64{
			"missing":          nil,
			"duplicate":        {row, row},
			"earlier overlap":  {{Off: slot - 1}, row},
			"later overlap":    {row, {Off: slot + 7}},
			"wrong object":     {{Off: slot, Info: kind, Addend: object + 8}},
			"symbol dependent": {{Off: slot, Info: kind | (1 << 32), Addend: object}},
			"wrong type":       {{Off: slot, Info: kind + 1, Addend: object}},
		} {
			if _, err := relativeTarget(machine, slot, object, rows); err == nil {
				t.Errorf("%s: accepted %s context relocation", machine, name)
			}
		}
	}
}

func TestLoadedContext(t *testing.T) {
	const base = 0x1000
	for machine, kind := range map[elf.Machine]uint64{
		elf.EM_RISCV:  uint64(elf.R_RISCV_RELATIVE),
		elf.EM_X86_64: uint64(elf.R_X86_64_RELATIVE),
	} {
		body := bytes.Repeat([]byte{0x5a}, 208)
		a := elf.Rela64{Off: base + 168, Info: kind, Addend: 0x1234}
		b := elf.Rela64{Off: base + 184, Info: kind, Addend: 0x5678}
		call := func(rows []elf.Rela64) ([]byte, error) {
			return loadedContext(machine, base, body, 0x1234, 0x5678, rows)
		}
		got, err := call([]elf.Rela64{{Off: base - 8}, b, a, {Off: base + 208}})
		want := bytes.Repeat([]byte{0x5a}, 208)
		copy(want[168:], []byte{0x34, 0x12, 0, 0, 0, 0, 0, 0})
		copy(want[184:], []byte{0x78, 0x56, 0, 0, 0, 0, 0, 0})
		if err != nil || !bytes.Equal(got, want) || !bytes.Equal(body, bytes.Repeat([]byte{0x5a}, 208)) {
			t.Fatalf("%s: wrong context or changed source bytes: %v", machine, err)
		}
		for name, bad := range map[string][]elf.Rela64{
			"missing": {a}, "duplicate": {a, b, a},
			"wrong callback":    {a, {Off: b.Off, Info: kind, Addend: a.Addend}},
			"overlapping start": {{Off: base - 7}, a, b},
			"extra pointer":     {a, b, {Off: base + 32}},
			"overlapping end":   {a, b, {Off: base + 207}},
		} {
			if _, err := call(bad); err == nil {
				t.Errorf("%s: accepted %s", machine, name)
			}
		}
	}
}
