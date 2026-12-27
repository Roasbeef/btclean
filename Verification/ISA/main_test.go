package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"hash/crc32"
	"testing"
)

func TestMemsetEntry(t *testing.T) {
	symbols := []elf.Symbol{
		{Name: "memset", Version: "GLIBC_2.27"},
		{Name: "wmemset", Version: "GLIBC_2.27"},
	}
	slot := elf.Rela64{Info: elf.R_INFO(1, uint32(elf.R_RISCV_JUMP_SLOT))}
	other := elf.Rela64{Info: elf.R_INFO(2, uint32(elf.R_RISCV_JUMP_SLOT))}
	got, err := pltEntry(elf.EM_RISCV, "memset", []elf.Rela64{other, slot}, symbols)
	if err != nil || got != 1 {
		t.Fatalf("wrong stub index %d, %v", got, err)
	}

	invalid := func(name string, relocs ...elf.Rela64) {
		t.Helper()
		if _, err := pltEntry(elf.EM_RISCV, "memset", relocs, symbols); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	invalid("absent import", other)
	invalid("duplicate relocation", slot, slot)
	invalid("nonzero addend", elf.Rela64{Info: slot.Info, Addend: 1})
	invalid("null symbol", elf.Rela64{})
	invalid("invalid index", elf.Rela64{Info: elf.R_INFO(3, uint32(elf.R_RISCV_JUMP_SLOT))})
	invalid("data relocation", elf.Rela64{Info: elf.R_INFO(1, uint32(elf.R_RISCV_64))})
	symbols[0].Version = "GLIBC_2.28"
	invalid("wrong symbol version", slot)
}

func TestMemmoveEntry(t *testing.T) {
	symbols := []elf.Symbol{
		{Name: "memset", Version: "GLIBC_2.27"},
		{Name: "memmove", Version: "GLIBC_2.27"},
	}
	fill := elf.Rela64{Info: elf.R_INFO(1, uint32(elf.R_RISCV_JUMP_SLOT))}
	move := elf.Rela64{Info: elf.R_INFO(2, uint32(elf.R_RISCV_JUMP_SLOT))}
	relocs := []elf.Rela64{move, fill}
	got, err := pltEntry(elf.EM_RISCV, "memmove", relocs, symbols)
	if err != nil || got != 0 {
		t.Fatalf("wrong memmove entry %d, %v", got, err)
	}
	if _, err := pltEntry(elf.EM_RISCV, "memmove", relocs[1:], symbols); err == nil {
		t.Fatal("accepted memset in place of memmove")
	}
	symbols[1].Section = 1
	if _, err := pltEntry(elf.EM_RISCV, "memmove", relocs, symbols); err == nil {
		t.Fatal("accepted locally defined memmove")
	}
}

func TestEmitRecords(t *testing.T) {
	var raw [64]byte
	for i := range raw {
		raw[i] = byte(i)
	}
	var out bytes.Buffer
	emitRecords(&out, "records", raw[:])

	const want = `def records : Array (BitVec 256) := #[
    0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x3f3e3d3c3b3a393837363534333231302f2e2d2c2b2a29282726252423222120]
`
	if out.String() != want {
		t.Fatalf("record order or little-endian packing changed: %q", out.String())
	}
}

func TestExtract(t *testing.T) {
	p := &elf.Prog{ProgHeader: elf.ProgHeader{
		Type: elf.PT_LOAD, Flags: elf.PF_R | elf.PF_X,
		Off: 2, Vaddr: 0x1000, Filesz: 4, Memsz: 12,
	}}
	section := &elf.Section{SectionHeader: elf.SectionHeader{
		Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_EXECINSTR,
		Addr: 0x1002, Size: 2, Offset: 4,
	}}
	f := &elf.File{Progs: []*elf.Prog{p}, Sections: []*elf.Section{nil, section}}
	raw := []byte{9, 8, 7, 6, 5, 4}
	fn := elf.Symbol{Name: "test", Info: byte(elf.STT_FUNC), Section: 1, Value: 0x1002, Size: 2}
	body, err := extract(f, raw, fn)
	if err != nil || !bytes.Equal(body, []byte{5, 4}) {
		t.Fatalf("extracted %x, %v", body, err)
	}

	invalid := func(what string) {
		t.Helper()
		if _, err := extract(f, raw, fn); err == nil {
			t.Errorf("accepted %s", what)
		}
	}
	section.Offset--
	invalid("section and segment offset disagreement")
	section.Offset++
	p.Filesz--
	invalid("function crossing into zero-fill")
	p.Filesz++
	p.Flags |= elf.PF_W
	invalid("writable code")
	p.Flags = elf.PF_R | elf.PF_X
	f.Progs = append(f.Progs, p)
	invalid("overlapping mappings")
	f.Progs = f.Progs[:1]
	fn.Size = 0
	invalid("empty function")
	if contains(^uint64(0), 2, ^uint64(0), 2) {
		t.Fatal("accepted a wrapping range")
	}

	p.Flags = elf.PF_R | elf.PF_W
	section.Addr, section.Size, section.Type = 0x1004, 8, elf.SHT_NOBITS
	section.Flags = elf.SHF_ALLOC | elf.SHF_WRITE
	fn = elf.Symbol{Name: script + "opcodeArrayRef", Info: byte(elf.STT_OBJECT),
		Section: 1, Value: 0x1004, Size: 8}
	if body, err := extract(f, raw, fn); err != nil || body != nil {
		t.Fatalf("zero-initialized pointer slot returned %x, %v", body, err)
	}
	p.Filesz++
	invalid("file-backed pointer in a zero-fill slot")

	p.Filesz--
	for _, name := range []string{binarySerializer, zeroBase} {
		fn.Name = name
		if body, err := extract(f, raw, fn); err != nil || body != nil {
			t.Fatalf("zero-filled word %s returned %x, %v", name, body, err)
		}
		fn.Size--
		invalid("short runtime word")
		fn.Size++
		p.Filesz++
		invalid("file-backed byte in runtime word")
		p.Filesz--
	}
	fn.Name = "runtime.writeBarrier"
	invalid("truncated write barrier state")
	p.Memsz, section.Size, fn.Size = 20, 16, 16
	if body, err := extract(f, raw, fn); err != nil || body != nil {
		t.Fatalf("zero-initialized barrier state returned %x, %v", body, err)
	}
	p.Filesz++
	invalid("file-backed byte in the barrier state")

	p.Filesz--
	p.Memsz, section.Size = 28, 24
	for _, name := range []string{falseVector, trueVector, emptyAssertCache} {
		fn.Name, fn.Size = name, 24
		if body, err := extract(f, raw, fn); err != nil || body != nil {
			t.Fatalf("zero-filled vector %s returned %x, %v", name, body, err)
		}
		fn.Size--
		invalid("short vector")
		fn.Size++
		p.Filesz++
		invalid("file-backed byte in vector")
		p.Filesz--
		fn.Value++
		invalid("vector outside zero-fill range")
		fn.Value--
	}
}

func TestErrorITab(t *testing.T) {
	raw := make([]byte, 32)
	binary.LittleEndian.PutUint64(raw[8:], 0x1234)
	p := &elf.Prog{ProgHeader: elf.ProgHeader{
		Type: elf.PT_LOAD, Flags: elf.PF_R, Vaddr: 0x1000, Filesz: 32, Memsz: 32,
	}}
	section := &elf.Section{SectionHeader: elf.SectionHeader{
		Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC, Addr: 0x1000, Size: 32,
	}}
	f := &elf.File{Progs: []*elf.Prog{p}, Sections: []*elf.Section{nil, section}}
	tab := elf.Symbol{Name: errorITab, Info: byte(elf.STT_OBJECT),
		Section: 1, Value: 0x1000, Size: 32}
	body, err := extract(f, raw, tab)
	if err != nil || !bytes.Equal(body, raw) {
		t.Fatalf("interface table returned %x, %v", body, err)
	}

	tab.Size = 24
	if _, err := extract(f, raw, tab); err == nil {
		t.Fatal("accepted an incomplete interface table")
	}

	tab.Size = 32
	p.Flags |= elf.PF_W
	if _, err := extract(f, raw, tab); err == nil {
		t.Fatal("accepted a writable interface table")
	}

	raw = make([]byte, 80)
	tab.Name, tab.Size = littleEndianITab, 80
	p.Filesz, p.Memsz, section.Size = 80, 80, 80
	if _, err := extract(f, raw, tab); err == nil {
		t.Fatal("accepted a writable byte order table")
	}
	p.Flags = elf.PF_R
	if body, err := extract(f, raw, tab); err != nil || !bytes.Equal(body, raw) {
		t.Fatalf("byte order table returned %x, %v", body, err)
	}
	tab.Size = 72
	if _, err := extract(f, raw, tab); err == nil {
		t.Fatal("accepted a byte order table missing the last method")
	}
}

func TestLocalCopies(t *testing.T) {
	for _, test := range []struct {
		machine      elf.Machine
		name         string
		linked, copy uint64
	}{
		{elf.EM_RISCV, scriptNum, 0x648e44, 0x5571fe},
		{elf.EM_RISCV, stackMove, 0x647b4e, 0x5d74a4},
		{elf.EM_X86_64, scriptNum, 0x829320, 0x6e63c0},
		{elf.EM_X86_64, scriptNum, 0x829320, 0x7c02d0},
		{elf.EM_X86_64, stackMove, 0x827ad0, 0x78c7c0},
		{elf.EM_X86_64, stackMove, 0x827ad0, 0x7bfa50},
	} {
		sym := elf.Symbol{Name: test.name, Value: test.linked}
		if !matchesSymbol(test.machine, test.name, sym) ||
			matchesSymbol(test.machine, stackCopy, sym) {

			t.Fatalf("wrong symbol selection at %#x", sym.Value)
		}
		other := elf.EM_RISCV
		if test.machine == elf.EM_RISCV {
			other = elf.EM_X86_64
		}
		if matchesSymbol(other, test.name, sym) {
			t.Fatalf("accepted %#x on the wrong machine", sym.Value)
		}
		sym.Value = test.copy
		if matchesSymbol(test.machine, test.name, sym) {
			t.Fatalf("accepted another local copy at %#x", sym.Value)
		}
	}
}

func TestEvalConstant(t *testing.T) {
	for _, sym := range append([]elf.Symbol{evalConstants[0], goDispatch, goExecute}, amd64Constants...) {
		t.Run(sym.Name, func(t *testing.T) {
			checkDispatchSection(t, sym)
		})
	}
}

func checkDispatchSection(t *testing.T, sym elf.Symbol) {
	t.Helper()

	sym.Section, sym.Info = 1, byte(elf.STT_OBJECT)
	section := &elf.Section{SectionHeader: elf.SectionHeader{
		Name: ".rodata", Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC,
		Addr: sym.Value, Size: sym.Size,
	}}
	p := &elf.Prog{ProgHeader: elf.ProgHeader{
		Type: elf.PT_LOAD, Flags: elf.PF_R, Vaddr: sym.Value, Filesz: sym.Size, Memsz: sym.Size,
	}}
	f := &elf.File{Progs: []*elf.Prog{p}, Sections: []*elf.Section{nil, section}}
	raw := make([]byte, sym.Size)
	raw[len(raw)-1] = 0x80
	if body, err := extract(f, raw, sym); err != nil || !bytes.Equal(body, raw) {
		t.Fatalf("dispatch table mismatch: %v", err)
	}
	for _, flags := range []elf.ProgFlag{elf.PF_R | elf.PF_W, elf.PF_R | elf.PF_X} {
		p.Flags = flags
		if _, err := extract(f, raw, sym); err == nil {
			t.Fatalf("accepted dispatch table with permissions %s", flags)
		}
	}
	p.Flags = elf.PF_R
	section.Name = ".text"
	if _, err := extract(f, raw, sym); err == nil {
		t.Fatal("accepted a dispatch table outside .rodata")
	}
}

func TestAllocationTypes(t *testing.T) {
	for _, machine := range []elf.Machine{elf.EM_RISCV, elf.EM_X86_64} {
		for _, typ := range allocationTypes {
			body := make([]byte, typ.descriptorSize())
			binary.LittleEndian.PutUint64(body, typ.size)
			binary.LittleEndian.PutUint64(body[8:], typ.ptrs)
			body[21], body[23] = typ.align, typ.kind
			fields := []int{0, 8, 21, 23}
			if typ.byteArray() {
				binary.LittleEndian.PutUint64(body[48:], byteType.address(machine))
				binary.LittleEndian.PutUint64(body[64:], typ.size)
				fields = append(fields, 48, 64)
			}
			if typ.kind == 22 {
				var elem allocation
				switch typ.name {
				case "ScriptErrorPointerType":
					elem = scriptErrorType
				case "ShaDigestPointerType":
					elem = shaDigestType
				case "TxInPointerType":
					elem = txInType
				case "TxOutPointerType":
					elem = txOutType
				case "ParsedSigPointerType":
					elem = parsedSigType
				case errorPointerType.name:
					elem = errorStringType
				default:
					t.Fatalf("missing test for %s", typ.name)
				}
				if len(body) != 56 {
					t.Fatalf("%s: incomplete pointer descriptor", typ.name)
				}
				binary.LittleEndian.PutUint64(body[48:], elem.address(machine))
				fields = append(fields, 48)
			}
			if typ.name == tagMapType.name {
				binary.LittleEndian.PutUint64(body[56:], hashType.address(machine))
				binary.LittleEndian.PutUint64(body[80:], 8+8*48)
				binary.LittleEndian.PutUint64(body[88:], 48)
				binary.LittleEndian.PutUint64(body[96:], 16)
				fields = append(fields, 56, 80, 88, 96)
			}
			if typ.byteArray() || typ.kind == 22 || typ.name == tagMapType.name {
				other := elf.EM_RISCV
				if machine == elf.EM_RISCV {
					other = elf.EM_X86_64
				}
				if err := checkAllocationType(other, typ.name, body); err == nil {
					t.Fatalf("%s: %s accepted the %s element pointer", typ.name, other, machine)
				}
			}
			if err := checkAllocationType(machine, typ.name, body); err != nil {
				t.Fatal(err)
			}
			if err := checkAllocationType(machine, typ.name, body[:len(body)-1]); err == nil {
				t.Fatalf("%s: accepted a truncated descriptor", typ.name)
			}
			for _, off := range fields {
				body[off] ^= 1
				if err := checkAllocationType(machine, typ.name, body); err == nil {
					t.Fatalf("%s: accepted a change at offset %d", typ.name, off)
				}
				body[off] ^= 1
			}
		}
	}
}

func TestDebugLink(t *testing.T) {
	link := make([]byte, 20)
	copy(link, "bitcoind.dbg")
	data := []byte("debug symbols")
	binary.LittleEndian.PutUint32(link[16:], crc32.ChecksumIEEE(data))
	if !debugMatches(link, data) || debugMatches(link[:19], data) || debugMatches(link, data[1:]) {
		t.Fatal("wrong debug file or CRC accepted, or valid pair rejected")
	}
	link[0]++
	if debugMatches(link, data) {
		t.Fatal("accepted a different debug file name")
	}
}

func TestAMD64MemmoveEntry(t *testing.T) {
	symbols := []elf.Symbol{
		{Name: "wmemmove", Version: "GLIBC_2.2.5"},
		{Name: "memmove", Version: "GLIBC_2.2.5"},
	}
	other := elf.Rela64{Info: elf.R_INFO(1, uint32(elf.R_X86_64_JMP_SLOT))}
	move := elf.Rela64{Info: elf.R_INFO(2, uint32(elf.R_X86_64_JMP_SLOT))}
	got, err := pltEntry(elf.EM_X86_64, "memmove", []elf.Rela64{other, move}, symbols)
	if err != nil || got != 1 {
		t.Fatalf("wrong amd64 memmove entry %d, %v", got, err)
	}

	invalid := func(reason string, relocs ...elf.Rela64) {
		t.Helper()
		if _, err := pltEntry(elf.EM_X86_64, "memmove", relocs, symbols); err == nil {
			t.Fatalf("accepted %s", reason)
		}
	}
	invalid("wide copy", other)
	invalid("duplicate", move, move)
	invalid("nonzero addend", elf.Rela64{Info: move.Info, Addend: 1})
	invalid("wrong architecture", elf.Rela64{Info: elf.R_INFO(2, uint32(elf.R_RISCV_JUMP_SLOT))})
	symbols[1].Version = "GLIBC_2.27"
	invalid("wrong symbol version", move)
}
