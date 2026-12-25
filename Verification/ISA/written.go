package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// writtenImages are Lean files with addresses and bytes of the Core binaries
// that this program does not generate. It compares them with the pinned files.
var writtenImages = []string{
	"CoreNumberImages.lean",
	"CoreNumberTables.lean",
	"CoreThrowImages.lean",
	"CoreVectorCopyImage.lean",
}

// writtenSymbols names the ELF symbol behind each address that has one.
var writtenSymbols = map[string]string{
	"NumberZero":            "_ZZ" + evalStem + "E6bnZero",
	"NumberOne":             "_ZZ" + evalStem + "E5bnOne",
	"EvalColdBase":          eval + ".cold",
	"StringDisposeBase":     "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE10_M_disposeEv",
	"AllocateExceptionBase": "__cxa_allocate_exception",
	"RuntimeErrorBase":      "_ZNSt13runtime_errorC1ERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE",
	"ThrowBase":             "__cxa_throw",
	"BeginCatchBase":        "__cxa_begin_catch",
	"EndCatchBase":          "__cxa_end_catch",
	"NumberErrorType":       "_ZTI15scriptnum_error",
	"NumberErrorEnd":        "_ZN15scriptnum_errorD1Ev",
	"VectorCopyBase":        "_ZNSt6vectorIhSaIhEEC1ERKS1_",
}

// writtenSizes lists the names whose byte array must span the whole symbol.
var writtenSizes = []string{"EvalCold", "StringDispose", "VectorCopy"}

// writtenUnnamed names the tables, the text and the exception records. They
// have no symbol of their own, so only their bytes are compared.
var writtenUnnamed = []string{"NumberDispatch", "NumberText", "NumberHandlers", "EvalHandlers"}

// writtenFrames names the records of .eh_frame. Each starts with its length.
var writtenFrames = []string{"FrameCommon", "NumberFrame", "EvalFrame"}

// stringNew is the constructor of std::string from a C string. The compiler
// kept several specialised copies of it in the x86-64 binary.
const stringNew = "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1IS3_EEPKcRKS3_"

var (
	writtenAddress = regexp.MustCompile(`(?m)^def (\w+) : BitVec 64 := 0x([0-9a-f]+)$`)
	writtenAny     = regexp.MustCompile(`(?m)^\s*(\w+ )*(def|abbrev) `)
	writtenArray   = regexp.MustCompile(`(?s)\ndef (\w+) : Array \(BitVec 8\) := #\[(.*?)\]`)
)

// written holds the addresses and the byte arrays of one Lean file.
type written struct {
	address map[string]uint64
	body    map[string][]byte
}

func parseWritten(source string) (written, error) {
	w := written{map[string]uint64{}, map[string][]byte{}}
	for _, m := range writtenAddress.FindAllStringSubmatch(source, -1) {
		value, err := strconv.ParseUint(m[2], 16, 64)
		if err != nil {
			return w, fmt.Errorf("%s: %w", m[1], err)
		}
		w.address[m[1]] = value
	}
	for _, m := range writtenArray.FindAllStringSubmatch(source, -1) {
		var body []byte
		for _, field := range strings.Split(m[2], ",") {
			value, err := strconv.ParseUint(strings.TrimSpace(field), 0, 8)
			if err != nil {
				return w, fmt.Errorf("%s: %w", m[1], err)
			}
			body = append(body, byte(value))
		}
		if _, ok := w.address[m[1]+"Base"]; !ok {
			return w, fmt.Errorf("%s: no address for these bytes", m[1])
		}
		w.body[m[1]] = body
	}
	// A definition in another layout must not escape the comparison.
	if n := len(writtenAny.FindAllString(source, -1)); n != len(w.address)+len(w.body) {
		return w, fmt.Errorf("read %d of %d definitions", len(w.address)+len(w.body), n)
	}
	return w, nil
}

// loadedBytes reads file-backed bytes at a linked address.
func loadedBytes(f *elf.File, addr uint64, size int) ([]byte, error) {
	for _, p := range f.Progs {
		if p.Type != elf.PT_LOAD || addr < p.Vaddr || addr+uint64(size) > p.Vaddr+p.Filesz {
			continue
		}
		body := make([]byte, size)
		if _, err := p.ReadAt(body, int64(addr-p.Vaddr)); err != nil {
			return nil, err
		}
		return body, nil
	}
	return nil, fmt.Errorf("%#x has no %d file-backed bytes", addr, size)
}

// checkWritten compares the definitions for one target and returns their number.
func (t target) checkWritten(f *elf.File, table []elf.Symbol, w written) (int, error) {
	count := 0
	for name, addr := range w.address {
		suffix, ok := strings.CutPrefix(name, t.name)
		if !ok {
			continue
		}
		count++
		base := strings.TrimSuffix(suffix, "Base")
		body, found := w.body[t.name+base]
		if found {
			loaded, err := loadedBytes(f, addr, len(body))
			if err != nil {
				return count, fmt.Errorf("%s: %w", name, err)
			}
			if !bytes.Equal(body, loaded) {
				return count, fmt.Errorf("%s differs from the pinned binary", name)
			}
		}
		if symbol, ok := writtenSymbols[suffix]; ok {
			s := t.symbol(table, symbol)
			if s.Value != addr {
				return count, fmt.Errorf("%s: %s is at %#x", name, symbol, s.Value)
			}
			for _, whole := range writtenSizes {
				if base == whole && uint64(len(body)) != s.Size {
					return count, fmt.Errorf("%s: %s has %d bytes", name, symbol, s.Size)
				}
			}
			continue
		}
		var want uint64
		switch suffix {
		case "StrlenPLTBase":
			want = t.libraryStub(f, new(bytes.Buffer), "strlen", "").Value
		case "MemcpyPLTBase":
			want = t.libraryStub(f, new(bytes.Buffer), "memcpy", "").Value
		case "NumberErrorTable":
			// An object points behind the offset and the type information.
			want = t.symbol(table, "_ZTV15scriptnum_error").Value + 16
		case "StringNewBase":
			same := slices.ContainsFunc(table, func(s elf.Symbol) bool {
				return strings.TrimSuffix(s.Name, ".constprop.0") == stringNew &&
					s.Value == addr && s.Size == uint64(len(body))
			})
			if !same {
				return count, fmt.Errorf("%s: no std::string constructor of this size", name)
			}
			continue
		default:
			if !found || !slices.Contains(writtenUnnamed, base) && !slices.Contains(writtenFrames, base) {
				return count, fmt.Errorf("%s: nothing to compare this address with", name)
			}
			if slices.Contains(writtenFrames, base) &&
				(len(body) < 4 || int(binary.LittleEndian.Uint32(body))+4 != len(body)) {

				return count, fmt.Errorf("%s: not one complete frame record", name)
			}
			continue
		}
		if addr != want {
			return count, fmt.Errorf("%s: expected %#x", name, want)
		}
	}
	return count, nil
}

// checkWrittenImages compares every file in writtenImages with both Core binaries.
func checkWrittenImages(root string) error {
	total, checked := 0, 0
	var files []written
	for _, name := range writtenImages {
		source, err := os.ReadFile(filepath.Join("../../BtcLean/Impl/ISA", name))
		if err != nil {
			return err
		}
		w, err := parseWritten(string(source))
		if err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
		files, total = append(files, w), total+len(w.address)
	}
	for _, t := range targets {
		if t.debugDigest == "" {
			continue
		}
		path := filepath.Join(root, t.path)
		f, _ := t.read(path, t.digest)
		debug, _ := t.read(path+".dbg", t.debugDigest)
		table, err := debug.Symbols()
		if err != nil {
			return err
		}
		for _, w := range files {
			n, err := t.checkWritten(f, table, w)
			if err != nil {
				return err
			}
			checked += n
		}
	}
	if checked != total {
		return fmt.Errorf("compared %d of %d addresses", checked, total)
	}
	fmt.Printf("%d addresses in %d Lean files match\n", checked, len(files))
	return nil
}
