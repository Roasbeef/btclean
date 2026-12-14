import BtcLean.Impl.ISA.X86.ExecuteNopFrame

/-!
  # The initial OP_0 leaves OP_NOP ready to execute

  The second tokenizer call has installed cursor two. Neither the
  push nor the prologues have counted a non-push opcode.

  Checked claims:
  * The operation count and both auxiliary depths are zero.
  * The second token advances the cursor to two and the engine
    still has minimal-data checking disabled.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

open BtcLean.Impl.Btcd.RiscV.Tokenizer (publishOne advanceCursor)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- At the current operation count, the alternate and conditional
stacks are empty and minimal-data mode is disabled. -/
def NopContextAt (m : Memory) (vm : Word) (n : Nat) : Prop :=
  readLE m (vm + 376) 8 = word n ∧ readLE m (vm + 360) 8 = 0 ∧
    readLE m (vm + 328) 8 = 0 ∧ readLE m (vm + 312) 1 = 0

/-- The first counted operation is still pending when the second
opcode runs. Both auxiliary depths and minimal-data mode remain zero. -/
def NopContext (m : Memory) (vm : Word) : Prop :=
  NopContextAt m vm 0

/-- Outside the tokenizer and the two updated fields, the constructed
engine values still apply at the second token. -/
theorem nopContext (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    NopContext (tokenStores (secondEntry s.mem (child old) vm main (r 5) ra)
      (child old) vm 1 97) vm := by
  have data := returnedFrame h
  have ctx (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (idx : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
      (sep : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (tokenStores (secondEntry s.mem (child old) vm main (r 5) ra)
        (child old) vm 1 97) (vm + off) n =
      readLE (completed m vm pair script 0 cap r main alt) (vm + off) n := by
    have frame : DisjointRead (child old) 440 (vm + off) n := by
      simpa using (separate clear).field off.toNat n fits
    have slot := frame.storeField 112 8 (by decide)
    have token := DisjointRead.atOffsets vm sep
    exact (tokenStores_read slot token _ _ _).trans
      ((repeatField (separate clear) fits idx _ _).trans
        ((afterZero_engine h clear fits depth ra).trans
          ((afterNext_read slot token _ _).trans
            ((prefix_framed _ _ _ _ _ _ _ frame).trans (data.bytes.read off n fits)))))
  simp (disch := decide) only [NopContext, NopContextAt, ctx, completed, txCopy,
    List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
    mainModel, stackStores, scriptsModel,
    assigned, ite_true, eq_self, fields, DisjointRead.read_field, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, Scan.read_eight]
  simp [readLE]

private theorem readTwo (m : Memory) (a : Word) :
    readLE (storeLE 4 m a 2) a 4 = 2 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

/-- The second linked width-one publication stores two in the
four-byte cursor field. -/
theorem secondCursor (heap : Memory) (sp vm : Word) (op : UInt8) :
    readLE (tokenStores heap sp vm 1 op) (vm + 204) 4 = 2 := by
  simp (disch := decide) only [tokenStores, oneMemory, publishOne, advanceCursor,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact readTwo _ _

end BtcLean.Impl.ISA.X86.Execute
