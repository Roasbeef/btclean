import BtcLean.Impl.ISA.RV64.OpCheckSigEnv
import BtcLean.Impl.ISA.RV64.WitnessWrapper
import BtcLean.Impl.ISA.Spend.BodyScripts

/-!
  # What the segwit verifier needs beside the CHECKSIG call on RV64

  The segwit verifier runs code that the legacy one does not use: the BIP143
  serializer, the double hash and the wire writers.

  Checked claims:
  * The code and the services stay available while their bytes do.
  * These facts and those of the opcode call give the surroundings of the
    serializer.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaCode linkedMore segwitTexts wrapper)
open BtcLean.Impl.ISA.Spend (TxRead.count)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The arguments of the BIP143 signature hash for a script of the given
length. -/
def Call.signs (c : Call) (size : Nat) (method : UInt8) (m : Memory) : Segwit.Args where
  tx := c.vm + 8
  hashType := method.toUInt32
  hashes := readLE m (c.vm + 96) 8
  index := word c.index
  script := c.cur.src
  size := word (size - c.cur.sep)
  cap := word (c.cur.cap - c.cur.sep)
  amount := readLE m (c.vm + 416) 8

/-- The linked code of the segwit verifier outside the secp256k1 package. -/
def witnessTexts : List (Word × Array (BitVec 8)) :=
  [(wrapper, btcdRV64SigVerifierVerify),
    (Segwit.here, btcdRV64WitnessSignatureHashFunc),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64ShaWriteBase, btcdRV64ShaWrite),
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes)] ++
    segwitTexts ++ HashDriver.texts ++ SegwitOutput.texts

/-- The code and the services of the segwit verifier. The callees of the
serializer need `e` bytes of stack and take at most `fee` from the heap. -/
structure WitnessServices (p : Permissions) (lib : Library) (H : GoHeap) (V : Service)
    (I : Word → Prop) (e fee : Nat) (m : Memory) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ witnessTexts, Linked p I m t
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I m (k.base, k.image)
  /-- The constants of the double hash. -/
  tables : ∀ t ∈ HashDriver.constants, Constant p I m t
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- Every run of a wire writer appends the bytes of its argument. -/
  wire : WireRuns p lib H e fee I m
  /-- CheckSignature returns the verdict of the secp256k1 package. -/
  checks : SigCache.Checks p lib H V
  /-- The code and constants of the package. -/
  given : EcdsaCode p I V m

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {m heap : Memory}
  {e fee : Nat} {I J : Word → Prop}

/-- The code and the services in a later memory, perhaps with more inputs. -/
theorem WitnessServices.now (serves : WitnessServices p lib H V I e fee m) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : WitnessServices p lib H V J e fee heap := by
  have constant {t : Word × Array (BitVec 8)} (h : Constant p I m t) : Constant p J heap t :=
    ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩
  exact { serves with
    texts := fun t mem => linkedMore (serves.texts t mem) sub same
    types := fun k => constant (serves.types k)
    tables := fun t mem => constant (serves.tables t mem)
    wire := serves.wire.widen sub same
    given := serves.given.now sub same }

/-- The surroundings of the serializer. -/
theorem WitnessServices.env (serves : WitnessServices p lib H V (a.Input p H m) e fee m)
    (deep : e + 776 ≤ a.depth) (env : Env p H S V E a c flags script sig key m)
    (frame : Frame p H S V E a c script sig key)
    (hashes : Span (a.Input p H m) (readLE m (c.vm + 96) 8) 96)
    (valid : c.index < TxRead.count m (c.vm + 8 + 8)) (method : UInt8) :
    Segwit.Env p lib H (a.depth - 24 - 176 - 432) (a.Input p H m) m e fee
      (c.signs script.length method m) (script.drop c.cur.sep) c.index := by
  have both {b : Word} {n : Nat} (h : Span (a.Input p H m) b n) :
      Span p.readable b n ∧ Span (a.Input p H m) b n := ⟨h.mono fun _ h => h.read, h⟩
  have small := frame.small
  have fits := frame.fits
  have room := fits.room
  have cut := fits.cut
  have code := env.cursor.code fits
  have size : (script.drop c.cur.sep).length = script.length - c.cur.sep := List.length_drop
  have text (t) (mem : t ∈ witnessTexts) := serves.texts t mem
  exact {
    code := text _ (by simp [witnessTexts])
    jump := text _ (by simp [witnessTexts])
    object := text _ (by simp [witnessTexts])
    append := text _ (by simp [witnessTexts])
    varBytes := text _ (by simp [witnessTexts])
    types := serves.types
    makes := serves.makes
    sha := serves.sha
    wire := serves.wire
    nested := by omega
    driver := fun t mem => text t (by
      unfold witnessTexts
      exact List.mem_append_left _ (List.mem_append_right _ mem))
    tables := serves.tables
    output := fun t mem => text t (List.mem_append_right _ mem)
    tx := Legacy.spans_mono (fun _ h => ⟨h.read, h⟩) env.tx
    short := fun j lt => (env.sized.lock lt).trans (by decide)
    full := env.sized.full
    lined := env.lined
    index := ⟨rfl, valid⟩
    hashes := both hashes
    script := both code.1
    size := ⟨congrArg word size.symm, by
      change _ ≤ (word (c.cur.cap - c.cur.sep)).toNat
      rw [word, BitVec.toNat_ofNat]
      omega, by
      change (word (c.cur.cap - c.cur.sep)).toNat < _
      rw [word, BitVec.toNat_ofNat]
      omega, by omega⟩
    bytes := ShaReply.reads rfl (by omega) code.2 }

end BtcLean.Impl.ISA.RV64.OpCheckSig
