import BtcLean.Impl.ISA.RV64.Parse.ScriptData
import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.ReaderFrame
import BtcLean.Impl.ISA.X86.Parse.ReaderSite

/-!
  # The bytes of a script in Core on x86-64

  The script reader takes the size from the stream, makes room and copies the
  bytes.

  Checked claims:
  * `scriptLeave`: the function returns with the caller's registers.
  * `scriptData`: the copy takes the bytes from the stream, or the function
    throws if there are too few.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part Spells Unused add_sub_cancel_word part_slice
  shown_slice copy_keep copy_trans changes_copy changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (cost Room failRoom StreamAt StreamBlock streamLimit readSize
  readBytes Made scriptLayout PairAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v w a b o d : Word}
  {size k : Nat} {bs rest xs : List UInt8} {x : UInt64} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags}

/-- A number below 2^32 that went through a 32-bit register. -/
theorem wide_short {n : Nat} (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp; omega)

/-- The outcome of the script reader. -/
abbrev ScriptRead (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs a b o : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 1 ⟨coreAMD64ReadScriptBase, r, f, m, fs⟩ a b size
    [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] bs
    (readBytes bs) fun x _ heap => Made H scriptLayout (H.taken m) o x heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem scriptLeave (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r w a b o size 4360 4368 32)
    (frame : ReaderFrame r v w heap) (feed : StreamAt (user p) H a b size rest heap)
    (found : readBytes bs = some (xs, rest)) (less : rest.length ≤ bs.length)
    (since : Since H [] [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] (cost 1 bs rest) m heap)
    (from_ : readLE m (r 4) 8 = w) (u4 : u 4 = r 4 - 104#64) (df : Forward u)
    (made : Made H scriptLayout (H.taken m) o xs heap) :
    Leads p lib ⟨coreAMD64ReadScriptBase + 400#64, u, g, heap, fs⟩
      (ScriptRead H r f m fs a b o size bs) := by
  have ⟨host, _, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have ⟨_, value⟩ := known
  have code' := code .readScript
  x_run code'
  x_run code'
  exact parsed_back from_.symm (by x_fact) (by x_keeps) (by x_fact) found less since feed made

set_option maxRecDepth 65536 in
/-- The copy of the bytes from the stream to `d`. -/
theorem scriptData (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r w a b o size 4360 4368 32)
    (stackTaken : H.Owned heap (r 4 - 4360#64) 4368) (frame : ReaderFrame r v w heap)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (room : Room H heap (failRoom + 1)) (size' : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (pos' : 0 < k) (small : k ≤ 5000000)
    (part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat) (limit' : x.toNat < 2 ^ 32)
    (since : Since H [] [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] k m heap)
    (dst : Owned (reads p) (writes p) 1 (d, k)) (dstTaken : H.Owned heap d k)
    (one : Apart (r 4 - 4360#64, 4368) (d, k)) (two : Apart (d, k) (a, 32))
    (three : Apart (d, k) (b, size)) (four : Apart (d, k) (r 7, 16))
    (new : Part (d, k) (o, 32) ∨ Unused H m (d, k)) (make : ∀ out, k ≤ rest.length →
      Since H [] [(a, 32), (d, k), (r 4 - 4360#64, 4256)] 0 heap out →
      Spells d (rest.take k) out → Made H scriptLayout (H.taken m) o (rest.take k) out)
    (from_ : readLE m (r 4) 8 = w) (slot : readLE heap (r 4 - 104#64) 8 = r 7)
    (u4 : u 4 = r 4 - 104#64) (df : Forward u) (u7 : u 7 = d) (u5 : u 5 = BitVec.ofNat 64 k)
    (u3 : u 3 = BitVec.ofNat 64 k) (u13 : u 13 = BitVec.ofNat 64 x.toNat) :
    Leads p lib ⟨coreAMD64ReadScriptBase + 175#64, u, g, heap, fs⟩
      (ScriptRead H r f m fs a b o size bs) := by
  have ⟨host, fail, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one', two', three', four', five', six', seven', eight'⟩ := site
  have ⟨⟨place, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  have ⟨pairShown, pairTaken, target⟩ := pair
  change Owned (reads p) (writes p) 8 (a, 32) at place
  change Shown (reads p) 1 (b, size) at data
  change Shown (reads p) 8 (r 7, 16) at pairShown
  have own : ∀ q ∈ [(a, 32), (d, k), (r 4 - 4360#64, 4256)], H.Owned heap q.1 q.2 := by
    simpa using ⟨objectTaken, dstTaken, taken_part stackTaken (by region)⟩
  unfold streamLimit at limit
  have code' := code .readScript
  x_run code'
  have wide : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k :=
    wide_short (by omega)
  simp only [wide, ← BitVec.ofNat_add]
  refine leads_branch (fun h => ?_) fun _ => ?_
  · bv_omega
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at h
    have none : readBytes bs = none := by
      rw [readBytes, size']
      exact ite_eq_right (by dsimp only; omega)
    x_fail .readScript using code fail from stackTaken, room
    exact .inr ⟨none, thrown⟩
  rw [toNat_small (by omega), toNat_small (by omega)] at h
  have enough : k ≤ rest.length := by omega
  obtain rfl : k = x.toNat := by omega
  have found : readBytes bs = some (rest.take x.toNat, rest.drop x.toNat) := by
    rw [readBytes, size']
    exact ite_eq_left enough
  have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, x.toNat) :=
    shown_slice data (by omega)
  have offStack : Apart (r 4 - 4360#64, 4368) (b + BitVec.ofNat 64 pos, x.toNat) :=
    two'.mono_right (part_slice (by omega))
  have offDst : Apart (d, x.toNat) (b + BitVec.ofNat 64 pos, x.toNat) :=
    three.mono_right (part_slice (by omega))
  x_run code'
  x_call (leads_copy (n := x.toNat) bytes (small := by omega)) with q m2 changes ⟨_, copied⟩
  have all : Changes [(a, 32), (d, x.toNat), (r 4 - 4360#64, 4256)] heap m2 := by region
  have arrived : Copy heap m2 d (b + BitVec.ofNat 64 pos) x.toNat := copy_trans copied
    (changes_copy (rs := [(r 4 - 112#64, 8)]) (by region) (by simpa using by region))
  have finish {u : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out) (stores : Changes [(a, 32)] m2 out)
      (top : u 4 = r 4 - 104#64) (df : Forward u) (first : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - x.toNat)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place' : j = pos + x.toNat ∨ j = 0 ∧ rest.length = x.toNat) :
      Leads p lib ⟨coreAMD64ReadScriptBase + 400#64, u, g, out, fs⟩
        (ScriptRead H r f m fs a b o size bs) := by
    have changes := all.trans (changes_parts stores (by simpa using .inl .refl))
    have step := Since.changes (H := H) changes own
    have block : Copy heap out b b size :=
      changes_copy changes (by simpa using ⟨off, three, by region⟩)
    refine scriptLeave env site (frame.copied (step.copy (taken_part stackTaken (by region)) ?_))
      (StreamBlock.advance feed.place spells fit enough block (step.owned objectTaken)
        (step.owned dataTaken) first last next place') found (by simp; omega) ?_ from_ top df
      (make out enough step ?_)
    · simpa using ⟨by region, by region, by region⟩
    · refine (since.trans step (by simp) ?_).less ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl .refl), new.imp_left fun part => .inr (.inl part),
          .inl (.inr (.inr (by region)))⟩
      · simp [cost]
        omega
    · exact (spells.take _).moved (copy_keep arrived stores (by simpa using two.symm)) (by simp)
  have code := env.code
  have code' := code .readScript
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have full : rest.length = x.toNat := by
      have := congrArg BitVec.toNat h
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · bv_omega
    x_run code' 400
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    x_run code' 400
    refine finish (j := 0) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;> try x_fact
    simp [full]
  · x_run code' 400
    refine leads_branch (fun _ => ?_) fun lt => absurd (Nat.le_refl _) lt
    refine finish (j := pos + x.toNat) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl) <;> try x_fact
    rw [show pos + x.toNat + (rest.length - x.toNat) = pos + rest.length by omega]

end BtcLean.Impl.ISA.X86.Parse
