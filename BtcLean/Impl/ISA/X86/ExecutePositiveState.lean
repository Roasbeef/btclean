import BtcLean.Impl.ISA.X86.ExecutePositive
import BtcLean.Impl.ISA.X86.ExecutePostDrop

/-!
  # The x86-64 engine after the first positive push

  The three writes to the item header and the payload store leave
  the engine untouched. Only the depth has changed since the first
  return from the tokenizer.

  Checked claims:
  * The first tokenizer result survives the allocation and push.
  * The engine still selects the plain second script with zero
    opcode index and empty conditional and alternate stacks.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (Plain numbered_read)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- Outside the main depth word, every engine field still holds
its value from the tokenizer return. -/
theorem Numbered.engine
    (result : Numbered p protect s.mem old vm main (r 5) ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    {off : Word} {k : Nat} (fits : off.toNat + k ≤ 440)
    (away : ∀ i : Fin k, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) :
    readLE out (vm + off) k =
      readLE (tokenMemory s.mem (child old) vm (r 5) ra op) (vm + off) k := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  have item := (itemEngine h).field off.toNat k fits
  have span := regions.engine.field off.toNat k fits
  have stack := (separate clear).field off.toNat k fits
  simp only [BitVec.ofNat_toNat] at item span stack
  have link := stack.storeField 40 8 (by decide)
  have call := stack.storeField 120 8 (by decide)
  refine (numbered_read (storage.apart span) (DisjointRead.atOffsets vm away) item heap n).trans ?_
  exact (regions.field frame keep fits).trans ((jumpStores_framed _ _ _ _ _ stack).trans
    ((link.read_store _ _).trans ((opcodeStores_framed _ _ _ _ _ _ stack).trans
      (call.read_store _ _))))

/-- An engine field outside the tokenizer and depth word retains
its constructor value. -/
theorem Numbered.original
    (result : Numbered p protect s.mem old vm main (r 5) ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    {off : Word} {k : Nat} (fits : off.toNat + k ≤ 440)
    (depth : ∀ i : Fin k, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
    (token : ∀ i : Fin k, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
    readLE out (vm + off) k = readLE s.mem (vm + off) k := by
  have stack : DisjointRead (child old) 440 (vm + off) k := by
    simpa using (separate clear).field off.toNat k fits
  exact (result.engine regions h clear frame fits depth).trans
    ((afterNext_read (stack.storeField 112 8 (by decide)) (DisjointRead.atOffsets vm token)
      _ _).trans (prefix_framed _ _ _ _ _ _ _ stack))

/-- The script index and form are unchanged, and the opcode index
and both auxiliary depths remain zero. -/
theorem Numbered.counts
    (result : Numbered p protect s.mem old vm main (r 5) ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main) :
    Plain out vm 1 ∧ readLE out (vm + 160) 8 = 0 ∧ readLE out (vm + 328) 8 = 0 ∧
      readLE out (vm + 360) 8 = 0 := by
  constructor
  · simp (disch := decide) only [Plain, result.original regions h clear frame]
    exact initialPlain h
  have data := returnedFrame h
  simp (disch := decide) only [result.original regions h clear frame, data.bytes.read,
    completed, txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    stacksModel, mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self,
    NewEngine.fields, DisjointRead.read_field, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    Scan.read_eight]
  simp [readLE]

end BtcLean.Impl.ISA.X86.Execute
