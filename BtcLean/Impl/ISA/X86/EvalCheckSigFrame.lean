import BtcLean.Impl.ISA.X86.EvalCheckSigInvoke

/-!
  # Preservation through the x86-64 CHECKSIG argument writes

  EvalChecksig's incoming stack contains the saved return link and
  four arguments. The only other writes are the old stack end and
  the one-byte Boolean. In particular, all input fields read between
  these writes have the values from handler entry.

  Checked claims:
  * Input reads in the frame from offsets 72 through 177 survive the
    initial stores and the first stack push.
  * All external reads outside these writes survive the full call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

variable {a : Word} {n : Nat}

/-- The frame after recording the occupied end. -/
def saved (m : Memory) (sp array : Word) : Memory :=
  storeLE 8 m (sp + 56) (array + 48)

/-- The complete writes through the caller's last instruction. -/
def atCall (m : Memory) (sp array : Word) : Memory :=
  called (prepared (saved m sp array) sp) sp

/-- The address after adding a suboffset to the frame prefix. -/
private theorem shift (sp : Word) (off : Word) :
    sp + 72 + (off - 72) = sp + off := by
  rw [BitVec.add_assoc, BitVec.add_comm 72, BitVec.sub_add_cancel]

private theorem preserved {k : Nat} {off : Word} (before : 72 ≤ off.toNat)
    (after : off.toNat + k ≤ 178) {addr : Word} {w : Nat}
    (gap : DisjointRead addr w (sp + 72) 106) :
    DisjointRead addr w (sp + off) k := by
  have delta : (off - 72).toNat = off.toNat - 72 := by
    rw [BitVec.toNat_sub_of_le before]; rfl
  have part := gap.field (off - 72).toNat k (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, shift] at part
  exact part

/-- The frame fields read while selecting the arguments have their
initial values after the occupied end is saved. -/
theorem savedRead (m : Memory) (sp array off : Word) (n : Nat)
    (lo : 72 ≤ off.toNat) (hi : off.toNat + n ≤ 178) :
    readLE (saved m sp array) (sp + off) n = readLE m (sp + off) n := by
  exact (preserved lo hi (.atOffsets sp (by decide))).read_store ..

/-- The same frame fields retain their initial values after the
Boolean store and first push. -/
theorem preparedRead (m : Memory) (sp array off : Word) (n : Nat)
    (lo : 72 ≤ off.toNat) (hi : off.toNat + n ≤ 178) :
    readLE (prepared (saved m sp array) sp) (sp + off) n = readLE m (sp + off) n := by
  have a : DisjointRead (sp - 8) 8 (sp + 72) 106 := by
    rw [BitVec.sub_eq_add_neg]
    exact .atOffsets sp (by decide)
  have b : DisjointRead (sp + 178) 1 (sp + 72) 106 := .atOffsets sp (by decide)
  rw [prepared, (preserved lo hi a).read_store, (preserved lo hi b).read_store,
    savedRead m sp array off n lo hi]

/-- Reads elsewhere in the machine survive the stack argument writes,
the saved end and the Boolean initialization. -/
theorem atCallRead (m : Memory) (array : Word)
    (arg : DisjointRead (sp - 40) 40 a n)
    (endPtr : DisjointRead (sp + 56) 8 a n) (ok : DisjointRead (sp + 178) 1 a n) :
    readLE (atCall m sp array) a n = readLE m a n := by
  have outside (i : Nat) (fit : i + 8 ≤ 40) := arg.storeField i 8 fit
  have a0 := outside 0 (by decide)
  have a1 := outside 8 (by decide)
  have a2 := outside 16 (by decide)
  have a3 := outside 24 (by decide)
  have a4 := outside 32 (by decide)
  simp only [atCall, called, prepared, saved, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd] at a0 a1 a2 a3 a4 ⊢
  rw [a0.read_store, a1.read_store, a2.read_store, a3.read_store, a4.read_store,
    ok.read_store, endPtr.read_store]

end BtcLean.Impl.ISA.X86.Eval.CheckSig
