package main

import (
	"bytes"
	"debug/elf"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// reflected names a function whose proof reads the code as one number. No
// generator writes these Lean files, so this program compares them with the
// pinned files.
type reflected struct {
	target, file, symbol string
}

var reflectedCode = []reflected{
	{"coreRV64", "RV64/CoreSha256/TransformCode.lean", "_ZN12_GLOBAL__N_16sha2569TransformEPjPKhm"},
	{"coreRV64", "RV64/CoreRipemd160/TransformCode.lean", "_ZN12_GLOBAL__N_19ripemd1609TransformEPjPKh"},
	{"coreRV64", "RV64/CoreSha1/TransformCode.lean", "_ZN12_GLOBAL__N_14sha19TransformEPjPKh"},
}

// reflectedPads lists the tables with the padding of a hash. The proofs name
// the address as a decimal literal on a line of its own.
var reflectedPads = []struct {
	target, file, line, symbol string
}{
	{"coreRV64", "RV64/CoreSha256/Program.lean", "abbrev padTable : Word := %d#64",
		"_ZZN7CSHA2568FinalizeEPhE3pad"},
	{"coreRV64", "RV64/CoreShortHash/Program.lean", "  | .ripemd160 => %d#64",
		"_ZZN10CRIPEMD1608FinalizeEPhE3pad"},
	{"coreRV64", "RV64/CoreShortHash/Program.lean", "  | .sha1 => %d#64",
		"_ZZN5CSHA18FinalizeEPhE3pad"},
}

// reflectedPointers lists the variables that hold the address of a function.
// The loader fills them in with a relative relocation.
var reflectedPointers = []struct {
	target, file, line, value, symbol string
}{
	{"coreRV64", "RV64/CoreSha256/Program.lean", "abbrev transformSlot : Word := %d#64",
		"readLE m transformSlot 8 = %d#64", "_ZN12_GLOBAL__N_16sha2569TransformEPjPKhm"},
}

var (
	reflectedBase = regexp.MustCompile(`(?m)^  base := 0x([0-9a-f]+)$`)
	reflectedSize = regexp.MustCompile(`(?m)^  size := ([0-9]+)$`)
	reflectedText = regexp.MustCompile(`(?m)^    "([0-9a-f]*)"$`)
)

// parseReflected reads the address and the bytes of a Lean file with one function.
func parseReflected(source string) (uint64, []byte, error) {
	base := reflectedBase.FindAllStringSubmatch(source, -1)
	size := reflectedSize.FindAllStringSubmatch(source, -1)
	if len(base) != 1 || len(size) != 1 || strings.Count(source, "\ndef ") != 1 {
		return 0, nil, fmt.Errorf("expected one function with an address and a size")
	}
	addr, err := strconv.ParseUint(base[0][1], 16, 64)
	if err != nil {
		return 0, nil, err
	}
	want, err := strconv.Atoi(size[0][1])
	if err != nil {
		return 0, nil, err
	}
	var text strings.Builder
	lines := reflectedText.FindAllStringSubmatch(source, -1)
	for _, line := range lines {
		text.WriteString(line[1])
	}
	// A line in another layout must not escape the comparison.
	if n := strings.Count(source, `"`); n != 2*len(lines) {
		return 0, nil, fmt.Errorf("read %d of %d strings", len(lines), n/2)
	}
	body, err := hex.DecodeString(text.String())
	if err != nil {
		return 0, nil, err
	}
	if len(body) != want {
		return 0, nil, fmt.Errorf("%d bytes instead of %d", len(body), want)
	}
	return addr, body, nil
}

// checkReflected compares the code of one function with its symbol.
func (t target) checkReflected(f *elf.File, table []elf.Symbol, r reflected, source string) error {
	addr, body, err := parseReflected(source)
	if err != nil {
		return err
	}
	s := t.symbol(table, r.symbol)
	if s.Value != addr || s.Size != uint64(len(body)) {
		return fmt.Errorf("%s is at %#x with %d bytes", r.symbol, s.Value, s.Size)
	}
	loaded, err := loadedBytes(f, addr, len(body))
	if err != nil {
		return err
	}
	if !bytes.Equal(body, loaded) {
		return fmt.Errorf("the code differs from the pinned binary")
	}
	return nil
}

// relative returns the variables that the loader sets to the given address.
func relative(f *elf.File, addr uint64) ([]uint64, error) {
	section := f.Section(".rela.dyn")
	if section == nil {
		return nil, fmt.Errorf("no relocations")
	}
	data, err := section.Data()
	if err != nil {
		return nil, err
	}
	kind := uint64(elf.R_RISCV_RELATIVE)
	if f.Machine == elf.EM_X86_64 {
		kind = uint64(elf.R_X86_64_RELATIVE)
	}
	var found []uint64
	for ; len(data) >= 24; data = data[24:] {
		if f.ByteOrder.Uint64(data[8:]) == kind && f.ByteOrder.Uint64(data[16:]) == addr {
			found = append(found, f.ByteOrder.Uint64(data))
		}
	}
	return found, nil
}

// checkReflectedImages compares the code and the constants of the hash proofs
// with the pinned binaries.
func checkReflectedImages(root string) error {
	read := func(name string) (string, error) {
		source, err := os.ReadFile(filepath.Join("../../BtcLean/Impl/ISA", name))
		return string(source), err
	}
	has := func(source, format string, value uint64) bool {
		return strings.Contains(source, fmt.Sprintf(format, value))
	}
	checked := 0
	for _, t := range targets {
		if !slices.ContainsFunc(reflectedCode, func(r reflected) bool { return r.target == t.name }) {
			continue
		}
		path := filepath.Join(root, t.path)
		f, _ := t.read(path, t.digest)
		names := f
		if t.debugDigest != "" {
			names, _ = t.read(path+".dbg", t.debugDigest)
		}
		table, err := names.Symbols()
		if err != nil {
			return err
		}
		for _, r := range reflectedCode {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			if err := t.checkReflected(f, table, r, source); err != nil {
				return fmt.Errorf("%s: %w", r.file, err)
			}
			checked++
		}
		for _, r := range reflectedPads {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			s := t.symbol(table, r.symbol)
			body, err := loadedBytes(f, s.Value, 64)
			if err != nil {
				return err
			}
			if s.Size != 64 || body[0] != 0x80 || bytes.Count(body[1:], []byte{0}) != 63 {
				return fmt.Errorf("%s is no table of the padding", r.symbol)
			}
			if !has(source, r.line+"\n", s.Value) {
				return fmt.Errorf("%s: %s is at %d", r.file, r.symbol, s.Value)
			}
			checked++
		}
		for _, r := range reflectedPointers {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			s := t.symbol(table, r.symbol)
			slots, err := relative(f, s.Value)
			if err != nil {
				return err
			}
			if len(slots) != 1 || !has(source, r.line+"\n", slots[0]) || !has(source, r.value+"\n", s.Value) {
				return fmt.Errorf("%s: %d is stored at %d", r.file, s.Value, slots)
			}
			checked++
		}
	}
	if want := len(reflectedCode) + len(reflectedPads) + len(reflectedPointers); checked != want {
		return fmt.Errorf("compared %d of %d entries", checked, want)
	}
	fmt.Printf("%d code images and constants of the hash proofs match\n", checked)
	return nil
}
