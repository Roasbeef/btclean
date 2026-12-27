import BtcLean.Impl.ISA.RV64.Parse.PairAt
import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.ReadCompact
import BtcLean.Impl.ISA.RV64.Parse.ScriptFrame
import BtcLean.Impl.ISA.RV64.Parse.ScriptLayout
import BtcLean.Impl.ISA.RV64.Parse.ScriptSite

/-!
  # The bytes of a script in Core on RV64

  The script reader takes the size from the stream, makes room and copies the
  bytes.

  Checked claims:
  * `scriptLeave`: the function returns with the caller's registers.
  * `scriptData`: the copy takes the bytes from the stream, or the function
    throws if there are too few.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Chain Wide

/-- A CompactSize and as many bytes. -/
def readBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  (readSize bs).bind fun x => takeBytes x.1.toNat x.2

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o d : Word}
  {size n k : Nat} {bs rest xs : List UInt8} {x : UInt64} {m heap : Memory} {r u : Nat → Word}

/-- The outcome of the script reader. -/
abbrev ScriptRead (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (a b o : Word) (size : Nat)
    (bs : List UInt8) : State → Prop :=
  Parsed H 1 ⟨coreRV64ReadScriptBase, r, m⟩ a b size [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] bs
    (readBytes bs) fun x _ heap => Made H scriptLayout (H.taken m) o x heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem scriptLeave (env : ParseHost p lib H cell kind v heap) (site : ScriptSite p r a b o size)
    (frame : ScriptFrame r v heap) (feed : StreamAt p H a b size rest heap)
    (found : readBytes bs = some (xs, rest)) (less : rest.length ≤ bs.length)
    (since : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] (cost 1 bs rest) m heap)
    (u2 : u 2 = r 2 - 160#64) (u23 : u 23 = cell) (kept : Keeps [3, 4] u r)
    (made : Made H scriptLayout (H.taken m) o xs heap) :
    Leads p lib ⟨coreRV64ReadScriptBase + 248#64, u, heap⟩ (ScriptRead H r m a b o size bs) := by
  have ⟨host, _, _, code, known⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := frame
  have ⟨_, value⟩ := known
  have code' := code .readScript
  rv_run code'
  rv_run code'
  exact parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps) found less since feed made

set_option maxRecDepth 65536 in
/-- The copy of the bytes from the stream to `d`. -/
theorem scriptData (env : ParseHost p lib H cell kind v heap) (site : ScriptSite p r a b o size)
    (stackTaken : H.Owned heap (r 2 - 4448#64) 4448) (frame : ScriptFrame r v heap)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (room : Room H heap (failRoom + 1)) (size' : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (pos' : 0 < k) (small : k ≤ 5000000)
    (part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat)
    (since : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] k m heap)
    (dst : Owned p.readable p.writable 1 (d, k)) (dstTaken : H.Owned heap d k)
    (one : Apart (r 2 - 4448#64, 4448) (d, k)) (two : Apart (d, k) (a, 32))
    (three : Apart (d, k) (b, size)) (four : Apart (d, k) (r 10, 16))
    (new : Part (d, k) (o, 32) ∨ Unused H m (d, k)) (make : ∀ out, k ≤ rest.length →
      Since H [] [(a, 32), (d, k), (r 2 - 4448#64, 4288)] 0 heap out →
      Spells d (rest.take k) out → Made H scriptLayout (H.taken m) o (rest.take k) out)
    (u2 : u 2 = r 2 - 160#64) (u10 : u 10 = d) (u18 : u 18 = BitVec.ofNat 64 k)
    (u19 : u 19 = BitVec.ofNat 64 k) (u21 : u 21 = r 10) (u23 : u 23 = cell)
    (u26 : u 26 = x.toBitVec) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadScriptBase + 194#64, u, heap⟩ (ScriptRead H r m a b o size bs) := by
  have ⟨host, fail, _, code, known⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one', two', three', four', five', six', seven', eight'⟩ := site
  have ⟨⟨_, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  have ⟨pairShown, pairTaken, target⟩ := pair
  have own : ∀ q ∈ [(a, 32), (d, k), (r 2 - 4448#64, 4288)], H.Owned heap q.1 q.2 := by
    simpa using ⟨objectTaken, dstTaken, taken_part stackTaken (by region)⟩
  unfold streamLimit at limit
  have code' := code .readScript
  rv_run code'
  rw [up_down (by omega), ← BitVec.ofNat_add]
  refine leads_branch (fun h => ?_) fun _ => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at h
    omega
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at h
    have none : readBytes bs = none := by
      rw [readBytes, size']
      exact ite_eq_right (by dsimp only; omega)
    rv_fail .readScript using code fail from stackTaken, room
    exact .inr ⟨none, thrown⟩
  rw [toNat_small (by omega), toNat_small (by omega)] at h
  have enough : k ≤ rest.length := by omega
  obtain rfl : k = x.toNat := by omega
  have found : readBytes bs = some (rest.take x.toNat, rest.drop x.toNat) := by
    rw [readBytes, size']
    exact ite_eq_left enough
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, x.toNat) :=
    shown_slice data (by omega)
  have offStack : Apart (r 2 - 4448#64, 4448) (b + BitVec.ofNat 64 pos, x.toNat) :=
    two'.mono_right (part_slice (by omega))
  have offDst : Apart (d, x.toNat) (b + BitVec.ofNat 64 pos, x.toNat) :=
    three.mono_right (part_slice (by omega))
  rv_run code'
  rv_call (leads_copy (n := x.toNat) bytes (small := by omega)) with q m2 changes ⟨_, copied⟩
  have all : Changes [(a, 32), (d, x.toNat), (r 2 - 4448#64, 4288)] heap m2 := by region
  have arrived : Copy heap m2 d (b + BitVec.ofNat 64 pos) x.toNat := copied
  have finish {u : Nat → Word} {out : Memory} {j : Nat} (env : ParseHost p lib H cell kind v out)
      (stores : Changes [(a, 32)] m2 out) (top : u 2 = r 2 - 160#64) (u23 : u 23 = cell)
      (kept : Keeps [3, 4] u r) (first : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - x.toNat)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + x.toNat ∨ j = 0 ∧ rest.length = x.toNat) :
      Leads p lib ⟨coreRV64ReadScriptBase + 248#64, u, out⟩
        (ScriptRead H r m a b o size bs) := by
    have changes := all.trans (changes_parts stores (by simpa using .inl .refl))
    have step := Since.changes (H := H) changes own
    have block : Copy heap out b b size := changes_copy changes (by simpa using ⟨off, three, by region⟩)
    refine scriptLeave env site (frame.copied (step.copy (taken_part stackTaken (by region)) ?_))
      (StreamBlock.advance feed.place spells fit enough block (step.owned objectTaken)
        (step.owned dataTaken) first last next place) found (by simp; omega) ?_ top u23 kept
      (make out enough step ?_)
    · simpa using ⟨by region, by region, by region⟩
    · refine (since.trans step (by simp) ?_).less ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl .refl), new.imp_left fun part => .inr (.inl part),
          .inl (.inr (.inr (by region)))⟩
      · simp [cost]
        omega
    · exact (spells.take _).copied (copy_keep arrived stores (by simpa using two.symm)) (by simp)
  have ⟨_, _, _, code, _⟩ := env
  have code' := code .readScript
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have full : rest.length = x.toNat := by
      have := congrArg BitVec.toNat h
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · bv_omega
    rv_run code'
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    rv_run code' 248
    refine finish (j := 0) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;> try rv_fact
    simp [full]
  · rv_run code'
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    refine finish (j := pos + x.toNat) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl) <;> try rv_fact
    rw [show pos + x.toNat + (rest.length - x.toNat) = pos + rest.length by omega]

end BtcLean.Impl.ISA.RV64.Parse
