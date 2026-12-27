package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"io"
	"log"
)

const (
	errECDSAParse   = script + "errECDSAParse"
	errorStringITab = "go:itab.*errors.errorString,error"
	parseErrorText  = "ecdsa public key or signature does not parse"

	buildSignatureScript       = "_ZN7CScriptlsERKSt6vectorIhSaIhEE"
	findAndDelete              = "_Z13FindAndDeleteR7CScriptRKS_"
	checkSignatureEncoding     = "_Z22CheckSignatureEncodingRKSt6vectorIhSaIhEEjP13ScriptError_t"
	isValidSignatureEncoding   = "_ZL24IsValidSignatureEncodingRKSt6vectorIhSaIhEE.isra.0"
	checkPubKeyEncoding        = "_ZL19CheckPubKeyEncodingRKSt6vectorIhSaIhEEjRK10SigVersionP13ScriptError_t"
	transactionChecker         = "34GenericTransactionSignatureCheckerI12CTransactionE"
	transactionCheckerVTable   = "_ZTV" + transactionChecker
	cachingChecker             = "_ZNK34CachingTransactionSignatureChecker"
	cachingCheckerVTable       = "_ZTV34CachingTransactionSignatureChecker"
	cuckooCache                = "_ZN11CuckooCache5cacheI7uint25620SignatureCacheHasherE"
	checkECDSASignature        = "_ZNK" + transactionChecker + "19CheckECDSASignatureERKSt6vectorIhSaIhEES6_RK7CScript10SigVersion"
	coreSignatureHash          = "_Z13SignatureHashI12CTransactionE7uint256RK7CScriptRKT_jiRKl10SigVersionPK26PrecomputedTransactionData"
	coreVerifyECDSASignature   = "_ZNK" + transactionChecker + "20VerifyECDSASignatureERKSt6vectorIhSaIhEERK7CPubKeyRK7uint256"
	corePubKeyVerify           = "_ZNK7CPubKey6VerifyERK7uint256RKSt6vectorIhSaIhEE"
	coreParseDerLax            = "_Z29ecdsa_signature_parse_der_laxP25secp256k1_ecdsa_signaturePKhm"
	coreSecpPubKeyParse        = "secp256k1_ec_pubkey_parse"
	coreSecpParseCompact       = "secp256k1_ecdsa_signature_parse_compact"
	coreSecpSignatureNormalize = "secp256k1_ecdsa_signature_normalize"
	coreSecpVerify             = "secp256k1_ecdsa_verify"
	coreSecpContextSlot        = "secp256k1_context_static"
	coreSecpContext            = "secp256k1_context_static_"
)

func (t target) symbol(table []elf.Symbol, name string) elf.Symbol {
	var found []elf.Symbol
	for _, sym := range table {
		if matchesSymbol(t.machine, name, sym) {
			found = append(found, sym)
		}
	}
	if len(found) != 1 {
		log.Fatalf("%s: expected one %s, got %d", t.path, name, len(found))
	}
	return found[0]
}

// Follow the file-backed Go interface to the string header and then to the literal.
// Both headers live in writable data. These bytes describe only the initial image.
func (t target) parseErrorData(f *elf.File, raw []byte, table []elf.Symbol, rodata elf.SectionIndex) []elf.Symbol {
	variable := t.symbol(table, errECDSAParse)
	value := must(extract(f, raw, variable))
	if f.ByteOrder.Uint64(value) != t.symbol(table, errorStringITab).Value {
		log.Fatalf("%s: wrong ECDSA parse error table", t.path)
	}
	object := elf.Symbol{
		Name: "ECDSAParseError", Info: byte(elf.STT_OBJECT), Section: variable.Section,
		Value: f.ByteOrder.Uint64(value[8:]), Size: 16,
	}
	header := must(extract(f, raw, object))
	text := elf.Symbol{
		Name: "ECDSAParseText", Info: byte(elf.STT_OBJECT), Section: rodata,
		Value: f.ByteOrder.Uint64(header), Size: f.ByteOrder.Uint64(header[8:]),
	}
	if string(must(extract(f, raw, text))) != parseErrorText {
		log.Fatalf("%s: wrong ECDSA parse message", t.path)
	}
	return []elf.Symbol{object, text}
}

// The first word is the offset to the complete object. The next nine
// words are the type information pointer followed by eight method pointers.
func checkerAddends(machine elf.Machine, base, method, verifyMethod uint64, relocs []elf.Rela64) ([9]uint64, error) {
	var addends [9]uint64
	kind, err := relativeKind(machine)
	if err != nil {
		return addends, err
	}
	for _, r := range relocs {
		if r.Off < base && base-r.Off < 8 {
			return addends, fmt.Errorf("checker overlap at %#x", r.Off)
		}
		if r.Off < base || r.Off-base >= 80 {
			continue
		}
		off := r.Off - base
		if off == 0 || off%8 != 0 || r.Info != kind || r.Addend <= 0 {
			return addends, fmt.Errorf("bad checker relocation at %#x", r.Off)
		}
		i := off/8 - 1
		if addends[i] != 0 {
			return addends, fmt.Errorf("duplicate checker relocation at %#x", r.Off)
		}
		addends[i] = uint64(r.Addend)
	}
	for i, a := range addends {
		if a == 0 {
			return addends, fmt.Errorf("missing checker relocation at %#x", base+uint64(i+1)*8)
		}
	}
	if addends[1] != method {
		return addends, fmt.Errorf("wrong CheckECDSASignature target %#x", addends[1])
	}
	if addends[7] != verifyMethod {
		return addends, fmt.Errorf("wrong VerifyECDSASignature target %#x", addends[7])
	}
	return addends, nil
}

// The active dynamic tables include both regular and jump relocations.
func (t target) dynamicRelocations(f *elf.File) []elf.Rela64 {
	rela := f.Section(".rela.dyn")
	if rela == nil || rela.Type != elf.SHT_RELA || rela.Entsize != 24 || rela.Size%24 != 0 ||
		int(rela.Link) >= len(f.Sections) || f.Sections[rela.Link] != f.Section(".dynsym") {

		log.Fatalf("%s: unexpected dynamic relocation layout", t.path)
	}
	plt := f.Section(".rela.plt")
	if plt == nil || plt.Addr != rela.Addr+rela.Size || plt.Entsize != 24 || plt.Size%24 != 0 {
		log.Fatalf("%s: unexpected PLT relocation layout", t.path)
	}
	// The RV64 linker counts the adjacent jump relocations in DT_RELASZ.
	size := rela.Size
	if t.machine == elf.EM_RISCV {
		size += plt.Size
	}
	for tag, want := range map[elf.DynTag]uint64{
		elf.DT_RELA: rela.Addr, elf.DT_RELASZ: size, elf.DT_RELAENT: rela.Entsize,
		elf.DT_JMPREL: plt.Addr, elf.DT_PLTRELSZ: plt.Size, elf.DT_PLTREL: uint64(elf.DT_RELA),
	} {
		vals := must(f.DynValue(tag))
		if len(vals) != 1 || vals[0] != want {
			log.Fatalf("%s: inconsistent %v", t.path, tag)
		}
	}
	relocs := make([]elf.Rela64, (rela.Size+plt.Size)/24)
	if err := binary.Read(io.MultiReader(rela.Open(), plt.Open()), f.ByteOrder, relocs); err != nil {
		log.Fatal(err)
	}
	return relocs
}

// Only the active dynamic RELA entries supply the target of a virtual call.
// In particular, the file-backed RV64 table alone contains zeroes.
func (t target) checkerRelocations(relocs []elf.Rela64, dst *bytes.Buffer, name string, table, method, verifyMethod elf.Symbol) {
	adds := must(checkerAddends(t.machine, table.Value, method.Value, verifyMethod.Value, relocs))
	fmt.Fprintf(dst, "\n/-- RELA addends for the type information and eight methods starting at table + 8. -/\n")
	fmt.Fprintf(dst, "def %s%sRelocations : Array (BitVec 64) := #[", t.name, name)
	for i, a := range adds {
		if i != 0 {
			dst.WriteString(",")
		}
		fmt.Fprintf(dst, "\n    %#x", a)
	}
	dst.WriteString("]\n")
	fmt.Fprintf(dst, "\n/-- The linked address of the first method slot in the transaction checker table. -/\n")
	fmt.Fprintf(dst, "def %s%sSlot : BitVec 64 := %#x\n", t.name, name, table.Value+16)
	fmt.Fprintf(dst, "\n/-- The first method's relative relocation addend, before adding the image bias. -/\n")
	fmt.Fprintf(dst, "def %s%sTarget : BitVec 64 := %#x\n", t.name, name, adds[1])
}

// Both the virtual table and the secp256k1 context use symbol-free relative relocations.
func relativeKind(machine elf.Machine) (uint64, error) {
	switch machine {
	case elf.EM_RISCV:
		return uint64(elf.R_RISCV_RELATIVE), nil
	case elf.EM_X86_64:
		return uint64(elf.R_X86_64_RELATIVE), nil
	default:
		return 0, fmt.Errorf("unsupported checker target %v", machine)
	}
}

// A single full-word relative relocation must point at the named object.
func relativeTarget(machine elf.Machine, slot, object uint64, relocs []elf.Rela64) (uint64, error) {
	kind, err := relativeKind(machine)
	if err != nil {
		return 0, err
	}
	var addr uint64
	for _, r := range relocs {
		if r.Off < slot && slot-r.Off >= 8 || r.Off > slot && r.Off-slot >= 8 {
			continue
		}
		if addr != 0 || r.Off != slot || r.Info != kind || r.Addend <= 0 || uint64(r.Addend) != object {
			return 0, fmt.Errorf("invalid relative pointer relocation at %#x", r.Off)
		}
		addr = object
	}
	if addr == 0 {
		return 0, fmt.Errorf("missing relative pointer relocation at %#x", slot)
	}
	return addr, nil
}

// loadedContext applies the two callback relocations at image bias zero.
// The public context slot and each callback are distinct pointers.
func loadedContext(machine elf.Machine, base uint64, body []byte, illegal, failure uint64, relocs []elf.Rela64) ([]byte, error) {
	if len(body) != 208 || base > ^uint64(0)-208 {
		return nil, fmt.Errorf("invalid static context at %#x", base)
	}
	for _, r := range relocs {
		if r.Off < base && base-r.Off >= 8 || r.Off >= base && r.Off-base >= 208 {
			continue
		}
		if r.Off != base+168 && r.Off != base+184 {
			return nil, fmt.Errorf("unexpected static context relocation at %#x", r.Off)
		}
	}
	out := bytes.Clone(body)
	for _, entry := range []struct{ off, target uint64 }{{168, illegal}, {184, failure}} {
		addr, err := relativeTarget(machine, base+entry.off, entry.target, relocs)
		if err != nil {
			return nil, err
		}
		binary.LittleEndian.PutUint64(out[entry.off:], addr)
	}
	return out, nil
}
