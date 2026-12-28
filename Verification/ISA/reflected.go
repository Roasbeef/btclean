package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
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
	{"btcdRV64", "RV64/GoSha256/BlockCode.lean", "crypto/internal/fips140/sha256.block.abi0"},
	{"btcdRV64", "RV64/GoSha1/BlockCode.lean", "crypto/sha1.blockGeneric"},
	{"btcdRV64", "RV64/GoRipemd160/BlockCode.lean", "golang.org/x/crypto/ripemd160._Block"},
}

// reflectedLibraries lists Lean files with many functions. Each definition is
// compared with the symbol that is listed for it.
var reflectedLibraries = []struct {
	target, file string
	symbols      [][2]string
}{
	{"coreRV64", "RV64/CoreSecp/Code.lean", [][2]string{
		{"feMulInnerCode", "secp256k1_fe_mul_inner"},
		{"feSqrInnerCode", "secp256k1_fe_sqr_inner"},
		{"feImplNormalizeCode", "secp256k1_fe_impl_normalize"},
		{"feImplNormalizeVarCode", "secp256k1_fe_impl_normalize_var"},
		{"feImplNormalizeWeakCode", "secp256k1_fe_impl_normalize_weak"},
		{"feImplNormalizesToZeroCode", "secp256k1_fe_impl_normalizes_to_zero"},
		{"feImplNormalizesToZeroVarCode", "secp256k1_fe_impl_normalizes_to_zero_var"},
		{"feImplSetB32ModCode", "secp256k1_fe_impl_set_b32_mod"},
		{"feImplGetB32Code", "secp256k1_fe_impl_get_b32"},
		{"feSqrtCode", "secp256k1_fe_sqrt"},
		{"feImplInvCode", "secp256k1_fe_impl_inv"},
		{"feImplInvVarCode", "secp256k1_fe_impl_inv_var"},
		{"scalarMul512Code", "secp256k1_scalar_mul_512"},
		{"scalarReduce512Code", "secp256k1_scalar_reduce_512"},
		{"scalarAddCode", "secp256k1_scalar_add.isra.0"},
		{"scalarNegateCode", "secp256k1_scalar_negate"},
		{"scalarSetB32Code", "secp256k1_scalar_set_b32"},
		{"scalarGetB32Code", "secp256k1_scalar_get_b32"},
		{"scalarSplitLambdaCode", "secp256k1_scalar_split_lambda"},
		{"scalarToSigned62Code", "secp256k1_scalar_to_signed62"},
		{"modinv64Code", "secp256k1_modinv64"},
		{"modinv64VarCode", "secp256k1_modinv64_var"},
		{"modinv64Normalize62Code", "secp256k1_modinv64_normalize_62"},
		{"modinv64UpdateDe62Code", "secp256k1_modinv64_update_de_62"},
		{"modinv64UpdateFg62VarCode", "secp256k1_modinv64_update_fg_62_var"},
		{"gejDoubleCode", "secp256k1_gej_double"},
		{"gejAddGeVarCode", "secp256k1_gej_add_ge_var"},
		{"gejAddZinvVarCode", "secp256k1_gej_add_zinv_var"},
		{"geSetXoVarCode", "secp256k1_ge_set_xo_var"},
		{"geSetGejCode", "secp256k1_ge_set_gej"},
		{"geSetGejVarCode", "secp256k1_ge_set_gej_var"},
		{"geFromStorageCode", "secp256k1_ge_from_storage"},
		{"geTableSetGlobalzCode", "secp256k1_ge_table_set_globalz.part.0"},
		{"ecmultOddMultiplesTableCode", "secp256k1_ecmult_odd_multiples_table"},
		{"ecmultWnafCode", "secp256k1_ecmult_wnaf.constprop.0"},
		{"ecmultStraussWnafCode", "secp256k1_ecmult_strauss_wnaf.constprop.0"},
		{"ecmultCode", "secp256k1_ecmult"},
		{"ecdsaSigVerifyCode", "secp256k1_ecdsa_sig_verify"},
		{"ecPubkeyParseCode", "secp256k1_ec_pubkey_parse"},
		{"pubkeySaveCode", "secp256k1_pubkey_save"},
		{"pubkeyLoadCode", "secp256k1_pubkey_load"},
		{"ecPubkeyTweakAddHelperCode", "secp256k1_ec_pubkey_tweak_add_helper"},
		{"ecdsaSignatureParseCompactCode", "secp256k1_ecdsa_signature_parse_compact"},
		{"ecdsaSignatureNormalizeCode", "secp256k1_ecdsa_signature_normalize"},
		{"ecdsaVerifyCode", "secp256k1_ecdsa_verify"},
		{"xonlyPubkeyParseCode", "secp256k1_xonly_pubkey_parse"},
		{"xonlyPubkeyTweakAddCheckCode", "secp256k1_xonly_pubkey_tweak_add_check"},
		{"schnorrsigChallengeCode", "secp256k1_schnorrsig_challenge"},
		{"schnorrsigVerifyCode", "secp256k1_schnorrsig_verify"},
		{"sha256WriteCode", "secp256k1_sha256_write"},
		{"sha256FinalizeCode", "secp256k1_sha256_finalize"},
	}},
}

// reflectedTables lists the tables of the block functions. A proof names the
// address of the first one on a line of its own, and the others follow it. The
// values are those of a file in BtcLean/Crypto.
var reflectedTables = []struct {
	target, file, line, spec string
	// The number of bytes of an entry.
	width int
	// The variables and the arrays of the specification.
	parts [][2]string
}{
	{"btcdRV64", "RV64/GoSha256/BlockRun.lean", "def constantsBase : Nat := 0x%x", "Sha256.lean", 4,
		[][2]string{{"crypto/internal/fips140/sha256._K", "roundConstants"}}},
	{"btcdRV64", "RV64/GoRipemd160/BlockRun.lean", "def tablesBase : Nat := 0x%x", "Ripemd160.lean", 8,
		[][2]string{
			{"golang.org/x/crypto/ripemd160._n", "leftOrder"},
			{"golang.org/x/crypto/ripemd160._r", "leftShift"},
			{"golang.org/x/crypto/ripemd160.n_", "rightOrder"},
			{"golang.org/x/crypto/ripemd160.r_", "rightShift"},
		}},
}

// reflectedPlaces lists other variables whose address a proof names on a line
// of its own.
var reflectedPlaces = []struct {
	target, file, line, symbol string
	size                       uint64
}{
	{"btcdRV64", "RV64/GoSha1/Program.lean", "abbrev fipsEnabled : Word × Nat := (0x%x#64, 1)",
		"crypto/fips140.enabled", 1},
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

// specTable reads an array of numbers from a file in BtcLean/Crypto. Each
// entry has the given number of bytes.
func specTable(source, name string, width int) ([]byte, error) {
	_, rest, found := strings.Cut(source, "\ndef "+name+" : Array ")
	kind, rest, open := strings.Cut(rest, " := #[")
	body, _, closed := strings.Cut(rest, "]")
	if !found || !open || !closed || kind != "UInt32" && kind != "Nat" {
		return nil, fmt.Errorf("no table %s", name)
	}
	var out []byte
	for _, word := range strings.Split(body, ",") {
		value, err := strconv.ParseUint(strings.TrimSpace(word), 0, 32)
		if err != nil {
			return nil, err
		}
		out = append(out, binary.LittleEndian.AppendUint64(nil, value)[:width]...)
	}
	return out, nil
}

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

// checkLibrary compares each function of a Lean file with its symbol.
func (t target) checkLibrary(f *elf.File, table []elf.Symbol, symbols [][2]string, source string) error {
	// Each function must be in the list, so that none escapes the comparison.
	if n := strings.Count(source, "hex_bytes%\n"); n != len(symbols) {
		return fmt.Errorf("%d functions instead of %d", n, len(symbols))
	}
	for _, pair := range symbols {
		_, rest, found := strings.Cut(source, "\ndef "+pair[0]+" : CodeNumeral where\n")
		if !found {
			return fmt.Errorf("no definition %s", pair[0])
		}
		// The definition ends at its first empty line.
		body, _, _ := strings.Cut(rest, "\n\n")
		one := reflected{t.name, "", pair[1]}
		if err := t.checkReflected(f, table, one, "\ndef "+pair[0]+" where\n"+body+"\n"); err != nil {
			return fmt.Errorf("%s: %w", pair[0], err)
		}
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

// checkReflectedImages compares the code and the constants of these proofs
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
		for _, r := range reflectedLibraries {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			if err := t.checkLibrary(f, table, r.symbols, source); err != nil {
				return fmt.Errorf("%s: %w", r.file, err)
			}
			checked += len(r.symbols)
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
		for _, r := range reflectedTables {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			spec, err := read("../../Crypto/" + r.spec)
			if err != nil {
				return err
			}
			next := t.symbol(table, r.parts[0][0]).Value
			if !has(source, r.line+"\n", next) {
				return fmt.Errorf("%s: %s is at %#x", r.file, r.parts[0][0], next)
			}
			for _, part := range r.parts {
				want, err := specTable(spec, part[1], r.width)
				if err != nil {
					return err
				}
				s := t.symbol(table, part[0])
				if s.Value != next || s.Size != uint64(len(want)) {
					return fmt.Errorf("%s: %s is at %#x with %d bytes", r.file, part[0], s.Value, s.Size)
				}
				body, err := loadedBytes(f, s.Value, len(want))
				if err != nil {
					return err
				}
				if !bytes.Equal(body, want) {
					return fmt.Errorf("%s differs from %s", part[0], part[1])
				}
				next += s.Size
				checked++
			}
		}
		for _, r := range reflectedPlaces {
			if r.target != t.name {
				continue
			}
			source, err := read(r.file)
			if err != nil {
				return err
			}
			s := t.symbol(table, r.symbol)
			if s.Size != r.size || !has(source, r.line+"\n", s.Value) {
				return fmt.Errorf("%s: %s is at %#x with %d bytes", r.file, r.symbol, s.Value, s.Size)
			}
			checked++
		}
	}
	want := len(reflectedCode) + len(reflectedPads) + len(reflectedPointers) + len(reflectedPlaces)
	for _, r := range reflectedLibraries {
		want += len(r.symbols)
	}
	for _, r := range reflectedTables {
		want += len(r.parts)
	}
	if checked != want {
		return fmt.Errorf("compared %d of %d entries", checked, want)
	}
	fmt.Printf("%d code images and constants of the proofs match\n", checked)
	return nil
}
