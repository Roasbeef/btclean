import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopStackAfter

/-!
  # An opcode function that calls two functions of btcd

  The VERIFY form of a check calls the function of the check and then
  abstractVerify. The first call can change every cell of the loop. The second
  call only removes the top item. This module joins both results. It is the
  same on both architectures.

  Checked claims:
  * After a successful first call, the second call finds the frame and the main
    stack that it needs.
  * Both changes together, with the rule of OP_VERIFY on the new state, meet
    the contract of the loop.
  * The words of the caller's frame outside the argument slots survive a call.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Ground Items Stage ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool ExecState ScriptError SigVersion)
open BtcLean.Script.Interpreter (verifyTop)

/-- What abstractVerify returns: nil if the top item is true, and an error
otherwise. After nil the other items stay on the stack. -/
def _root_.BtcLean.Impl.ISA.Handler.Verified (G : Ground) (items : List Item) (err : Word)
    (heap : Memory) : Prop :=
  match items with
  | [] => err ≠ 0
  | x :: rest => if castToBool x.bytes then err = 0 ∧ Items G rest heap else err ≠ 0

/-- The same opcode when the bytes of `J` are also inputs. -/
def Visit.join (v : Visit) (J : Word → Prop) : Visit := { v with I := fun x => v.I x ∨ J x }

/-- The same run with another bound on the heap for each opcode. -/
def Job.pay (j : Job) (fee : Nat) : Job := { j with fee }

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g err : Word} {I J : Word → Prop}
  {rs : List (Word × Nat)} {cost fee o : Nat} {start m heap out : Memory} {j : Job} {v : Visit}
  {mid : ExecState} {res : Except ScriptError ExecState}

/-- A word of the frame that is not an argument slot survives a call. -/
theorem frame_word (f : GoFrame p H a g I start m)
    (owned : ∀ r ∈ rs, GoOwned p H a I r.1 r.2 m)
    (s : GoSpent H a.sp (slots a.sp :: rs) cost m heap) (gap : o + 8 ≤ 8 ∨ 48 ≤ o)
    (fits : o + 8 ≤ a.top) (small : o ≤ 4096) :
    readLE heap (a.sp + word o) 8 = readLE m (a.sp + word o) 8 := by
  have low := (f.held.base f.held.write).1
  refine s.read (f.slot fits) fun r mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Segwit.gap_disjoint (b := 8) (k := 40) (by omega) (by omega) (by omega)
  · intro i lt
    by_contra! inside
    have far := (owned r mem).off.2 _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at far
    have near := f.held.off_high far (off := o + i) (n := 1) (by omega)
    rw [show a.sp + word o + BitVec.ofNat 64 i = a.sp + word (o + i) by
      rw [word, word, BitVec.ofNat_add, BitVec.add_assoc], BitVec.sub_self] at near
    exact absurd near (by decide)

/-- New heap bytes as inputs. -/
theorem joined_frame (f : GoFrame p H a g I start m) (s : GoSpent H a.sp rs cost m heap)
    (spare : ∀ x, I x → Outside rs x) (fresh : ∀ x, J x → H.live heap x ∧ ¬H.live m x) :
    GoFrame p H a g (fun x => I x ∨ J x) heap heap :=
  (s.frame f spare).rebase.protect (fun x mem => f.used.free_off f.held (fresh x mem).2)
    fun x mem => GoHeap.fresh_safe f.used.whole (fresh x mem).2 (fresh x mem).1

/-- abstractVerify on RV64 writes only a part of what an opcode on the main
stack may change. -/
theorem depth_cells (pl : Place) (sp : Word) :
    ∀ r ∈ [slots sp, (pl.vm + 296, 8)], r ∈ stackCells pl sp := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)

/-- A larger bound on the heap weakens the result. -/
theorem After.pay (h : After j v m res err heap) (le : j.fee ≤ fee) :
    After (j.pay fee) v m res err heap :=
  match res, h with
  | .ok _, ⟨cost, spent, nil, J, conds, room, less, rest⟩ =>
    ⟨cost, spent, nil, J, conds, room, less.trans (Nat.add_le_add_right le _), rest⟩
  | .error _, ⟨cost, spent, bad, less⟩ =>
    ⟨cost, spent, bad, less.trans (Nat.add_le_add_right le _)⟩

/-- After a successful first call, abstractVerify can run, and its result
completes the rule. -/
theorem After.second (h : Given j v m) (done : After j v m (.ok mid) err heap) :
    err = 0 ∧ ∃ (J : Word → Prop) (items : List Item), mid.stack = items.map Item.bytes ∧
      Stage (ground j (v.join J) heap) v.a heap ∧ Items (ground j (v.join J) heap) items heap ∧
      (∀ x, v.I x → heap x = m x) ∧
      ∀ (e : ScriptError) (cost fee : Nat) (last : Word) (out : Memory), j.fee + cost ≤ fee →
        GoSpent j.H v.a.sp (stackCells j.pl v.a.sp) cost heap out →
        Handler.Verified (ground j (v.join J) heap) items last out →
        (∀ x, v.I x ∨ J x → out x = heap x) ∧
          After (j.pay fee) v m (verifyTop e mid) last out := by
  obtain ⟨paid, spent, nil, J, conds, room, less, fresh, place, holds⟩ := done
  have top : 48 ≤ v.a.top := h.area.2.ge
  have spare : ∀ x, v.I x →
      Outside (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) x := by
    intro x mem r one
    rcases List.mem_cons.mp one with rfl | one
    · exact h.frame.held.off_high (h.frame.off x mem) (by change 8 + 40 ≤ v.a.top; omega)
    · exact (h.holds.owned r one).apart x mem
  have frame := joined_frame h.frame spent spare fresh
  obtain ⟨items, eq, stack⟩ := holds.stack
  refine ⟨nil, J, items, eq, holds.stage frame, stack,
    fun x mem => spent.kept x (h.frame.safe x mem) (spare x mem), ?_⟩
  intro e cost fee last out le more value
  have one : ∀ r ∈ [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)],
      ∃ k ∈ [1, 5], (cells j.pl conds room j.ctx.sigVersion)[k]? = some r := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨5, by simp, rfl⟩
  have wide (c : Word) (n : Nat) :
      GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl c n j.ctx.sigVersion) cost heap out := by
    refine more.wider (fun r mem => ?_) le_rfl
    simp only [stackCells, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (List.mem_of_getElem? (i := 1) rfl)
    · exact .tail _ (List.mem_of_getElem? (i := 5) rfl)
  have same := holds.inputs (J := fun _ => False) frame top (wide conds room)
  refine ⟨fun x mem => (same x mem).2, paid + cost, spent.trans (wide v.conds v.room), ?_⟩
  have less : paid + cost + (j.pay fee).hoard mid.validationWeight room ≤
      (j.pay fee).fee + (j.pay fee).hoard v.st.validationWeight v.room := by
    change paid + cost + j.hoard mid.validationWeight room ≤
      fee + j.hoard v.st.validationWeight v.room
    omega
  cases items with
  | nil =>
    rw [verifyTop, eq]
    exact ⟨value, (Nat.le_add_right _ _).trans less⟩
  | cons x rest =>
    simp only [verifyTop, eq, List.map_cons]
    by_cases yes : castToBool x.bytes
    · simp only [Handler.Verified, yes, ↓reduceIte] at value ⊢
      refine ⟨value.1, J, conds, room, less, fun x mem => ⟨more.grown.live x (fresh x mem).1,
        (fresh x mem).2⟩, place, ?_⟩
      exact holds.rebuild [1, 5] ⟨fun x mem => ⟨mem, (same x mem).2⟩, fun r mem =>
          ⟨(holds.still r mem).after more.grown, holds.quiet frame top (wide conds room) r mem⟩⟩
        (fun i q at_ ne => (holds.others frame top more [1, 5] one at_ ne).1)
        (fun r mem => (holds.owned r mem).after more.grown) (.inr ⟨rest, rfl, value.2⟩)
        (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl⟩)
        (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, by decide, rfl, rfl⟩)
    · simp only [Handler.Verified, yes, Bool.false_eq_true, ↓reduceIte] at value ⊢
      exact ⟨value, (Nat.le_add_right _ _).trans less⟩

end BtcLean.Impl.ISA.Loop
