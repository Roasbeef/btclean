import BtcLean.Impl.ISA.RV64.Parse.Malloc
import BtcLean.Impl.ISA.RV64.Parse.ScriptData
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # Reading a script in Core on RV64

  Checked claims:
  * `leads_readScript`: the function fills the empty script object with the
    bytes that the decoder of the specification gives, and throws exactly if
    the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Chain Wide

private theorem short_size {bs : List UInt8} (h : readSize bs = none) : readBytes bs = none := by
  rw [readBytes, h]
  rfl

/-- The room for a failure, and for the first part of a script. -/
def scriptRoom : Nat := units 5000000 + (failRoom + 1)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o : Word}
  {size : Nat} {bs rest : List UInt8} {m heap : Memory} {r u : Nat → Word} {x : UInt64}

set_option maxRecDepth 65536 in
/-- The run behind the choice of the first part of `k` bytes. -/
private theorem scriptPart {k : Nat} (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b o size 4448 32) (stackTaken : H.Owned heap (r 2 - 4448#64) 4448)
    (taken : H.Owned heap o 32) (frame : ReaderFrame r v heap)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (room : Room H heap scriptRoom) (found : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (some : 0 < k) (small : k ≤ 5000000)
    (part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat)
    (since : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] 0 m heap)
    (empty : readLE heap (o + 28#64) 4 = 0#64) (u2 : u 2 = r 2 - 160#64)
    (u8 : u 8 = BitVec.ofNat 64 k) (u18 : u 18 = 0#64) (u19 : u 19 = BitVec.ofNat 64 k)
    (u21 : u 21 = r 10) (u23 : u 23 = cell) (u24 : u 24 = o) (u25 : u 25 = 28#64)
    (u26 : u 26 = x.toBitVec) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadScriptBase + 120#64, u, heap⟩ (ScriptRead H r m a b o size bs) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have code' := code .readScript
  rv_run code'
  rw [short_word (by omega), up_down (by omega)]
  rv_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [toNat_small (by omega)] at h
    rv_run code'
    rv_heap (leads_malloc (n := k) heaps (small := by unfold largeLimit; omega)
      (room := room.less (by unfold scriptRoom units; omega))) with q m2 same keeps ⟨grant, nonzero⟩
    have code' := code .readScript
    rv_run code'
    refine leads_branch (fun h => absurd h nonzero) fun _ => ?_
    rv_run code'
    rv_call (leads_copy (n := 0) bytes (src := shown_none) (dst := owned_none)
      (two := apart_none) (gap := none_apart)) with q3 m3 changes ⟨_, copied⟩
    replace changes := changes_parts (qs := [(r 2 - 4256#64, 4096)]) changes
      (by simpa using ⟨part_none, by region⟩)
    have back : readLE m3 (r 2 - 152#64) 8 = q 10 := by
      rv_fact
    have code' := code .readScript
    rv_run code'
    have code' := code .readScript
    rw [word_add, short_word (by omega)] at code' env ⊢
    refine leads_branch (fun no => ?_) fun _ => ?_
    · rw [toNat_small (by omega)] at no
      omega
    rv_run code' 194
    refine leads_pause (known := fun out => Changes [(o, 32)] m3 out ∧
      readLE out (o + 28#64) 4 = BitVec.ofNat 64 (k + 29) ∧ readLE out o 8 = q 10 ∧
      ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact; rw [BitVec.ushiftRight_zero, short_low, short_plain (by omega)],
        by rv_fact, env⟩ fun out ⟨stores, size', ptr, env⟩ => ?_
    have new := unused_grant grant
    have span := grant.span
    have got : H.Owned heap (r 2 - 4448#64) 4328 := taken_part stackTaken (by region)
    have one' := (Since.grant grant).parts (T := [(o, 32), (r 2 - 4448#64, 4328)])
      (by simpa using .inr (by region))
    have two' : Since H [] [(o, 32), (r 2 - 4448#64, 4328)] 0 m2 out :=
      .changes (by region) (by simpa using ⟨one'.owned taken, one'.owned got⟩)
    have step := one'.inside two' (by simp [Covered, Part.refl])
    have own := two'.owned grant.owned
    have offStack := new.apart stackTaken
    have offStream := new.apart feed.objectTaken
    have offBytes := new.apart feed.dataTaken
    have offPair := new.apart pair.taken
    have offObject := new.apart taken
    have total : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] k m out :=
      (since.trans step (by simp) (by
        simpa using ⟨.inl (.inr (.inl .refl)), .inl (.inr (.inr (by region)))⟩)).less
          (by unfold units; omega)
    refine scriptData (d := q 10) env site (step.owned stackTaken)
      (frame.copied (step.copy (taken_part stackTaken (by region))
        (by simpa using ⟨by region, by region⟩)))
      (feed.since step (by simpa using ⟨five, by region⟩) (by simpa using ⟨six, by region⟩))
      (pair.since step (by simpa using ⟨seven, by region⟩))
      (room.after step (by unfold scriptRoom units; omega)) found less some small part total
      ⟨⟨Nat.mod_one _, span.1, fun i lt => (span.2 i lt).1⟩, span.1, fun i lt => (span.2 i lt).2⟩
      own offStack.symm offStream offBytes offPair (.inr (new.since since))
      (fun last enough more text => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
    have same := more.copy (step.owned taken) (by simpa using ⟨five.symm, offObject, by region⟩)
    have count : (rest.take k).length = k := by simp; omega
    exact made_long (d := q 10) (by omega) (by rv_fact) (by rw [count]; rv_fact) text
      (by rw [count]; exact ⟨Nat.mod_one _, span.1, fun i lt => (span.2 i lt).1⟩)
      (by rw [count]; exact grant.fits) (by rw [count]; exact more.owned own)
      (by rw [count]; exact new.since since)
  · rw [toNat_small (by omega)] at h
    rv_run code'
    refine leads_branch (fun no => absurd no (by simp)) fun _ => ?_
    rv_run code' 194
    refine leads_pause (known := fun out => Changes [(o + 28#64, 4)] heap out ∧
      readLE out (o + 28#64) 4 = BitVec.ofNat 64 k ∧ ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact; rw [BitVec.ushiftRight_zero, short_low, short_plain (by omega)], env⟩
      fun out ⟨stores, size', env⟩ => ?_
    have step := Since.changes (H := H) stores (by simpa using taken_part taken (by region))
    have total : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] k m out :=
      (since.trans step (by simp) (by simpa using .inl (.inr (.inl (by region))))).less (by omega)
    refine scriptData (d := o) env site (step.owned stackTaken)
      (frame.copied (changes_copy stores (by simpa using by region)))
      (feed.since step (by simpa using by region) (by simpa using by region))
      (pair.since step (by simpa using by region)) ((room.still step).less (by decide)) found less
      some small part total ?_ (step.owned (taken_part taken (by region))) (by region) (by region)
      (by region) (by region) (.inl (by region)) (fun last enough more text => ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
    · exact owned_head object (by omega)
    · have same := more.copy (a := o + 28#64) (n := 4) (step.owned (taken_part taken (by region)))
        (by simpa using ⟨by region, by region, by region⟩)
      have count : (rest.take k).length = k := by simp; omega
      exact made_short (by omega) (by rw [count]; rv_fact) text

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the size. -/
private theorem scriptBody (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b o size 4448 32) (stackTaken : H.Owned heap (r 2 - 4448#64) 4448)
    (taken : H.Owned heap o 32) (frame : ReaderFrame r v heap)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (room : Room H heap scriptRoom) (found : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (limit : x.toNat ≤ sizeLimit)
    (since : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] 0 m heap)
    (empty : readLE heap (o + 28#64) 4 = 0#64) (u2 : u 2 = r 2 - 160#64)
    (u10 : u 10 = BitVec.ofNat 64 x.toNat)
    (u21 : u 21 = r 10) (u23 : u 23 = cell) (u24 : u 24 = o) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadScriptBase + 84#64, u, heap⟩ (ScriptRead H r m a b o size bs) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  unfold sizeLimit at limit
  have code' := code .readScript
  rv_run code'
  rw [short_word (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have zero : x.toNat = 0 := ofNat_zero (by omega) h
    refine scriptLeave (xs := []) (rest := rest) env site frame feed ?_ (by omega)
      (since.less (Nat.zero_le _)) (by rv_fact) (by rv_fact) (by rv_keeps)
      (made_short (by simp) (by rw [empty]; rfl) .nil)
    rw [readBytes, found, Option.bind_some, zero]
    exact ite_eq_left (Nat.zero_le _)
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => h (by rw [zero])
  rv_run code'
  rw [short_word (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [toNat_small (by omega)] at h
    refine scriptPart env site stackTaken taken frame feed pair room found less pos h (.inl rfl)
      since empty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
    exact BitVec.eq_of_toNat_eq (by simp)
  · rw [toNat_small (by omega)] at h
    rv_run code' 120
    refine scriptPart (k := 5000000) env site stackTaken taken frame feed pair room found less
      (by decide) (by omega) (.inr ⟨rfl, by omega⟩)
      since empty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
    exact BitVec.eq_of_toNat_eq (by simp)

set_option maxRecDepth 65536 in
/-- The script reader. -/
theorem leads_readScript (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b o size 4448 32)
    (r11 : r 11 = o) (stackTaken : H.Owned m (r 2 - 4448#64) 4448)
    (feed : StreamAt p H a b size bs m) (pair : PairAt p H (r 10) a m) (taken : H.Owned m o 32)
    (empty : readLE m (o + 28#64) 4 = 0#64) (room : Room H m scriptRoom) :
    Leads p lib ⟨coreRV64ReadScriptBase, r, m⟩ (ScriptRead H r m a b o size bs) := by
  subst r11
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  have code' := code .readScript
  rv_run code'
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v heap ∧
    Changes [(r 2 - 4448#64, 4448)] m heap ∧ ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, env⟩ fun m1 ⟨frame, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using stackTaken)
  have empty : readLE m1 (r 11 + 28#64) 4 = 0#64 := by rv_fact
  have low := now.owned stackTaken
  have pair := pair.since now (by simpa using four)
  have feed := feed.since now (by simpa using one) (by simpa using two)
  have taken := now.owned taken
  have ⟨pairShown, pairTaken, target⟩ := pair
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by rv_side)) (room := (room.still now).less (by decide)))
    or (fun none _ thrown => .inr ⟨short_size none, thrown⟩)
    with x rest q m2 found less same step feed2 ⟨q10, limit⟩
  have frame : ReaderFrame r v m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 11, 32), (r 2 - 4448#64, 4448)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have same := step.copy taken (by simpa using ⟨by region, by region⟩)
  refine scriptBody env site (step.owned low) (step.owned taken) frame feed2 (pair.since step
    (by simpa using ⟨by region, by region⟩)) ((room.still now).still step.free) found
    (size_takes found) limit
    (now'.trans step.free (by simp) ?_) (by rv_fact)
    (by rv_fact) (by rw [q10]; exact BitVec.eq_of_toNat_eq (by simp)) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_keeps)
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    forall_eq_or_imp, forall_eq]
  exact ⟨.inl (.inl .refl), .inl (.inr (.inr (by region)))⟩

end BtcLean.Impl.ISA.RV64.Parse
