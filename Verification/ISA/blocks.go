package main

import (
	"bytes"
	"debug/elf"
	"encoding/csv"
	"errors"
	"fmt"
	"log"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

// blocks.tsv lists the linked functions and constants of block validation. Each
// row names a Lean module, a target, a definition and its source. The source is
// a symbol, a symbol with an address if several share the name, or a range of
// read-only data.
const blockTable = "blocks.tsv"

const blockHeader = `import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Linked code of block validation: %s

  Verification/ISA copies these bytes from the pinned executables. The rows of
  Verification/ISA/blocks.tsv select them. Add the bias of the loader to the
  addresses of the Core binaries. The addresses of the btcd binaries are fixed.
-/

namespace BtcLean.Impl.ISA.BlockImages

set_option maxRecDepth 65536
`

type blockRow struct {
	module, target, name, symbol string
	address, size                uint64
}

func readBlockRows() ([]blockRow, error) {
	file, err := os.Open(blockTable)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	table := csv.NewReader(file)
	table.Comma, table.Comment, table.FieldsPerRecord, table.LazyQuotes = '\t', '#', 6, true
	records, err := table.ReadAll()
	if err != nil {
		return nil, err
	}
	var rows []blockRow
	seen := map[string]bool{}
	for _, r := range records {
		row := blockRow{module: r[0], target: r[1], name: r[2], symbol: r[3]}
		for i, field := range []*uint64{&row.address, &row.size} {
			if r[4+i] == "-" {
				continue
			}
			if *field, err = strconv.ParseUint(r[4+i], 0, 64); err != nil {
				return nil, fmt.Errorf("%s: %w", row.name, err)
			}
		}
		if row.symbol == "-" && (row.address == 0 || row.size == 0) {
			return nil, fmt.Errorf("%s: data needs an address and a size", row.name)
		}
		if seen[row.target+row.name] {
			return nil, fmt.Errorf("%s: two rows for %s", row.name, row.target)
		}
		seen[row.target+row.name] = true
		rows = append(rows, row)
	}
	return rows, nil
}

// find returns the only symbol with the name and, if given, the address of the row.
func (row blockRow) find(table []elf.Symbol) (elf.Symbol, error) {
	var found elf.Symbol
	count := 0
	for _, s := range table {
		if s.Name != row.symbol || elf.ST_TYPE(s.Info) != elf.STT_FUNC || s.Size == 0 ||
			row.address != 0 && s.Value != row.address || count != 0 && s.Value == found.Value {
			continue
		}
		found = s
		count++
	}
	if count != 1 {
		return found, fmt.Errorf("%s: %d functions named %s", row.name, count, row.symbol)
	}
	return found, nil
}

// constantBytes reads file-backed data that no segment lets the program write.
func constantBytes(f *elf.File, raw []byte, address, size uint64) ([]byte, error) {
	for _, p := range f.Progs {
		if p.Type != elf.PT_LOAD || !contains(p.Vaddr, p.Memsz, address, size) {
			continue
		}
		if p.Flags&elf.PF_W != 0 || !contains(p.Vaddr, p.Filesz, address, size) ||
			!contains(0, uint64(len(raw)), p.Off, p.Filesz) {
			return nil, fmt.Errorf("%#x: expected read-only file-backed data", address)
		}
		start := p.Off + address - p.Vaddr
		return raw[start : start+size], nil
	}
	return nil, fmt.Errorf("%#x: outside the load segments", address)
}

// blockModule is a Lean module under construction.
type blockModule struct {
	bytes.Buffer
	target    string
	functions []string
}

// emitFamily lists the functions of the module as one family of images.
func (m *blockModule) emitFamily(name string) {
	if len(m.functions) == 0 {
		return
	}
	label := func(function string) string {
		return strings.ToLower(function[:1]) + function[1:]
	}
	fmt.Fprintf(m, "\n/-- The functions of %s. -/\ninductive %s where\n", name, name)
	for _, f := range m.functions {
		fmt.Fprintf(m, "  /-- See `%s%s`. -/\n  | %s\n", m.target, f, label(f))
	}
	fmt.Fprintf(m, "\n/-- The image of each function. -/\ndef %s.image : %s → CodeImage\n", name, name)
	for _, f := range m.functions {
		fmt.Fprintf(m, "  | .%s => ⟨%s%sBase, %s%s⟩\n", label(f), m.target, f, m.target, f)
	}
}

// blockImages returns the generated Lean modules by path.
func blockImages(root string) (map[string][]byte, error) {
	rows, err := readBlockRows()
	if err != nil {
		return nil, err
	}
	modules := map[string]*blockModule{}
	done := 0
	for _, t := range targets {
		path := filepath.Join(root, t.path)
		f, raw := t.read(path, t.digest)
		symbols := f
		if t.debugDigest != "" {
			symbols, _ = t.read(path+".dbg", t.debugDigest)
		}
		table, err := symbols.Symbols()
		if err != nil {
			return nil, err
		}
		for _, row := range rows {
			if row.target != t.name {
				continue
			}
			done++
			dst := modules[row.module]
			if dst == nil {
				dst = &blockModule{target: t.name}
				fmt.Fprintf(dst, blockHeader, row.module)
				modules[row.module] = dst
			}
			if dst.target != t.name {
				return nil, fmt.Errorf("%s: two targets in one module", row.module)
			}
			address, label := row.address, "the constant"
			var body []byte
			if row.symbol == "-" {
				body, err = constantBytes(f, raw, row.address, row.size)
			} else {
				var s elf.Symbol
				if s, err = row.find(table); err == nil {
					address, label = s.Value, row.symbol
					body, err = extract(f, raw, s)
				}
				dst.functions = append(dst.functions, row.name)
			}
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(dst, "\n/-- Linked address of %s. -/\n", label)
			fmt.Fprintf(dst, "def %s%sBase : BitVec 64 := %#x\n", t.name, row.name, address)
			fmt.Fprintf(dst, "\n/-- Bytes of %s in increasing address order. -/\n", label)
			emitBytes(&dst.Buffer, t.name+row.name, body)
		}
	}
	if done != len(rows) {
		return nil, errors.New("a row of blocks.tsv names an unknown target")
	}
	out := map[string][]byte{}
	for name, dst := range modules {
		dst.emitFamily(name)
		dst.WriteString("\nend BtcLean.Impl.ISA.BlockImages\n")
		out["../../BtcLean/Impl/ISA/BlockImages/"+name+".lean"] = dst.Bytes()
	}
	return out, nil
}

// checkBlockImages compares the modules with the pinned files or writes them.
func checkBlockImages(root string, write bool) error {
	modules, err := blockImages(root)
	if err != nil {
		return err
	}
	for path, data := range modules {
		if write {
			if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
				return err
			}
			if err := os.WriteFile(path, data, 0644); err != nil {
				return err
			}
		} else if have, err := os.ReadFile(path); err != nil {
			return err
		} else if !bytes.Equal(have, data) {
			return fmt.Errorf("%s differs from pinned ELF data", path)
		}
	}
	log.Printf("%d block validation modules", len(modules))
	return nil
}
