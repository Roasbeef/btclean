package main

import (
	"bytes"
	"debug/elf"
	"fmt"
	"strings"
)

// The signature cache takes a reader-writer lock and changes single bits with
// atomic operations. RV64 reads the addresses of the lock functions from the
// global offset table and calls libatomic. On x86-64 the lock functions have
// PLT stubs, and the atomic operations are single instructions.
var coreCacheStubs = map[elf.Machine][]image{
	elf.EM_RISCV: {
		{"__atomic_fetch_or_1", "AtomicFetchOr"},
		{"__atomic_fetch_and_1", "AtomicFetchAnd"},
	},
	elf.EM_X86_64: {
		{"pthread_rwlock_rdlock", "ReadLock"},
		{"pthread_rwlock_wrlock", "WriteLock"},
		{"pthread_rwlock_unlock", "Unlock"},
	},
}

// libstdc++ skips the lock if the address of __pthread_key_create is zero,
// which means that the program has no threads.
var coreCacheSlots = map[elf.Machine][]image{
	elf.EM_RISCV: {
		{"pthread_rwlock_rdlock", "ReadLockGOT"},
		{"pthread_rwlock_wrlock", "WriteLockGOT"},
		{"pthread_rwlock_unlock", "UnlockGOT"},
		{"__pthread_key_create", "ThreadsGOT"},
	},
	elf.EM_X86_64: {
		{"__pthread_key_create", "ThreadsGOT"},
	},
}

// importSlot finds the global offset table entry that the dynamic linker fills
// with the address of an imported function.
func importSlot(machine elf.Machine, name string, relocs []elf.Rela64,
	symbols []elf.Symbol) (uint64, error) {

	version, kind := "GLIBC_2.27", uint32(elf.R_RISCV_64)
	if machine == elf.EM_X86_64 {
		version, kind = "GLIBC_2.2.5", uint32(elf.R_X86_64_GLOB_DAT)
	}
	var slot uint64
	for _, rel := range relocs {
		id := elf.R_SYM64(rel.Info)
		if id == 0 || elf.R_TYPE64(rel.Info) != kind {
			continue
		}
		if int(id) > len(symbols) {
			return 0, fmt.Errorf("invalid dynamic symbol index %d", id)
		}
		sym := symbols[id-1]
		if sym.Name != name {
			continue
		}
		if sym.Section != elf.SHN_UNDEF || sym.Version != version ||
			rel.Addend != 0 || rel.Off == 0 || slot != 0 {
			return 0, fmt.Errorf("unexpected %s relocation at %#x", name, rel.Off)
		}
		slot = rel.Off
	}
	if slot == 0 {
		return 0, fmt.Errorf("missing %s relocation", name)
	}
	return slot, nil
}

// cacheImports writes the addresses of the table entries and returns the stubs.
func (t target) cacheImports(f *elf.File, dst *bytes.Buffer, relocs []elf.Rela64) []elf.Symbol {
	symbols := must(f.DynamicSymbols())
	for _, entry := range coreCacheSlots[t.machine] {
		slot := must(importSlot(t.machine, entry.symbol, relocs, symbols))
		fmt.Fprintf(dst, "\n/-- Linked address of the global offset table entry of %s. -/\n", entry.symbol)
		fmt.Fprintf(dst, "def %s%s : BitVec 64 := %#x\n", t.name, entry.suffix, slot)
	}
	var stubs []elf.Symbol
	for _, entry := range coreCacheStubs[t.machine] {
		stubs = append(stubs, t.libraryStub(f, dst, entry.symbol, entry.suffix))
	}
	return stubs
}

// cacheStub names the image of a stub that cacheImports returned.
func (t target) cacheStub(symbol string) (string, bool) {
	name, stub := strings.CutSuffix(symbol, "@plt")
	if !stub {
		return "", false
	}
	suffix, ok := lookup(coreCacheStubs[t.machine], name)
	return suffix + "PLT", ok
}
