import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactSend

/-!
  # Writes inside the encoder stack and scratch

  Checked claims:
  * The encoder stack and eight-byte buffer preserve the wire writer.
  * The live count sender retains the earlier receiver.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- An in-bounds store region in the encoder stack is a subregion of
the driver's whole stack footprint. -/
theorem wireStackField {a : Word} {k : Nat}
    (stack : DisjointRead 0x7000 (shaScratch driverSP + 160) a k)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ serializerSP.toNat) :
    DisjointRead sp n a k := by
  have large : serializerSP.toNat ≤ 0x7000 + (shaScratch driverSP + 160) := by decide
  have field := stack.storeField (sp.toNat - 0x7000) n (by omega)
  have eq : (0x7000 : Word) + word (sp.toNat - 0x7000) = sp := by
    change word 0x7000 + word _ = sp
    unfold word
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
    rfl
  rw [eq] at field
  exact field

/-- The encoder may write its own stack above the installed guard
without disturbing the current digest, code or interface. -/
theorem WireWriter.stack (ready : WireWriter m prior) (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ serializerSP.toNat) :
    WireWriter heap prior := by
  apply ready.after
  · exact fun _ _ stack _ => frame _ _ (wireStackField stack lo hi)
  · exact frame _ _ (separate (by omega) (by decide) (.inl (hi.trans (by decide))))
  exact ready.stream.after frame (separate (by omega) (by decide) (.inl (hi.trans (by decide))))

/-- The eight-byte transmission buffer is distinct from the hash
receiver and the dynamic method slot. -/
theorem WireWriter.fill (ready : WireWriter m prior) (frame : Framed m heap buffer 8) :
    WireWriter heap prior := by
  apply ready.after
  · exact fun _ _ _ region => frame _ _ (region.storeField 384 8 (by decide))
  · exact frame _ _ (separate (by decide) (by decide) (by decide))
  exact ready.stream.after frame (separate (by decide) (by decide) (by decide))

/-- The three ordered effects at a count call preserve the same live writer. -/
theorem CompactSend.writer (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) (ready : WireWriter s.mem prior) :
    WireWriter t.mem prior := by
  obtain ⟨lo, hi⟩ := entry.room
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  rw [sent.mem, compactPush]
  apply WireWriter.stack (sp := sp) (n := 8) _ (fun _ _ gap => gap.read_store _ _)
    (by omega) (by omega)
  apply WireWriter.fill _ (compactBytes_frame _ _ _)
  exact ready.stack (compactSaved_frame _ _ _ _ _ _) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
