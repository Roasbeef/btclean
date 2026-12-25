import BtcLean.Impl.ISA.RV64.MultisigTables

/-!
  # Calls of proved functions by btcd's RV64 opcodeCheckMultiSig

  The opcode calls functions of btcd that have their own proofs. Each proof
  says that only the stack area of the call and free heap memory change.

  Checked claims:
  * Such a call keeps every fact that holds between two steps.
  * The inputs of the opcode are inputs of the call.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp b g : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e d ops cost more k n deep top : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m heap : Memory} {l : List (Nat × Word)}
  {a : StackArea} {x : Item}

/-- A call whose frame base lies `k` bytes lower, with `top` bytes of argument
slots. -/
theorem Paused.stepped (h : Paused p H I sp depth c start d ops cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (step : StackArea.Step H ((⟨sp, depth, 648⟩ : StackArea).callee k deep n) more m heap)
    (low : k + deep ≤ depth) (args : n ≤ k + (8 + top))
    (inner : FrameWords.Inner l (8 + top) 648 = true) (fits : 8 + top ≤ 648)
    (link : ∀ i < 8, heap (sp + word i) = m (sp + word i)) :
    Paused p H I sp depth c start d ops (cost + more) l heap ∧
      GoSpent H sp [(sp + word 8, top)] more m heap := by
  have spent : GoSpent H sp [(sp + word 8, top)] more m heap :=
    GoSpent.step h.frame step low (by change k ≤ depth; omega) args (.head _) link
  exact ⟨h.call (rs := []) frame spent inner fits (fun _ no => by cases no)
    (fun _ _ _ no => by cases no) (fun _ no => by cases no), spent⟩

/-- The inputs of the opcode are inputs of the call. -/
theorem seen_input (f : GoFrame p H a g I start m) (h : Span (Seen p I) b n) :
    Span (a.Input p H m) b n := h.mono fun x h => ⟨h.1, f.off x h.2, f.safe x h.2⟩

/-- An item still has its first bytes. -/
theorem item_now (f : GoFrame p H a g I start m) (h : x.At p I start) :
    Deletion.Stored x.ptr x.bytes m := fun i hi =>
  (f.same _ (h.1.2 i hi).2).trans (h.2.1 i hi)

/-- The code of the opcode is loaded. -/
theorem linked_now {t : Word × Array (BitVec 8)} (f : GoFrame p H a g I start m)
    (h : Linked p I start t) : Span (H.Safe a.sp m) t.1 t.2.size ∧ Text.Mapped t.1 t.2 m :=
  ⟨h.2.1.mono f.safe, h.now f⟩

end BtcLean.Impl.ISA.RV64.Multisig
