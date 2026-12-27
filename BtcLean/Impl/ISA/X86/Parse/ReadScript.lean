import BtcLean.Impl.ISA.RV64.Parse.ReadScript
import BtcLean.Impl.ISA.X86.Parse.ReadCompact
import BtcLean.Impl.ISA.X86.Parse.ScriptData

/-!
  # Reading a script in Core on x86-64

  Checked claims:
  * `leads_readScript`: the function fills the empty script object with the
    bytes that the decoder of the specification gives, and throws exactly if
    the decoder refuses.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part Spells Unused unused_grant changes_copy
  changes_parts ofNat_zero)
open BtcLean.Impl.ISA.RV64.Parse (cost Room failRoom StreamAt readSize sizeLimit scriptRoom
  readBytes takeBytes Made scriptLayout PairAt made_short made_long size_takes short_low
  owned_head)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

private theorem short_size {bs : List UInt8} (h : readSize bs = none) : readBytes bs = none := by
  rw [readBytes, h]
  rfl

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v w a b o : Word}
  {size : Nat} {bs rest : List UInt8} {x : UInt64} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags}

set_option maxRecDepth 65536 in
/-- The run that makes room for the bytes. -/
private theorem scriptBody (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r w a b o size 4360 4368 32)
    (stackTaken : H.Owned heap (r 4 - 4360#64) 4368)
    (taken : H.Owned heap o 32) (frame : ReaderFrame r v w heap)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (room : Room H heap scriptRoom) (found : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (limit : x.toNat ≤ sizeLimit)
    (since : Since H [] [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] 0 m heap)
    (from_ : readLE m (r 4) 8 = w) (slot : readLE heap (r 4 - 104#64) 8 = r 7)
    (empty : readLE heap (o + 28#64) 4 = 0#64) (u4 : u 4 = r 4 - 104#64) (df : Forward u)
    (u0 : u 0 = BitVec.ofNat 64 x.toNat) (u3 : u 3 = 0#64) (u14 : u 14 = o) :
    Leads p lib ⟨coreAMD64ReadScriptBase + 88#64, u, g, heap, fs⟩
      (ScriptRead H r f m fs a b o size bs) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  unfold sizeLimit at limit
  have code' := code .readScript
  x_run code'
  have low : BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 32 x.toNat := short_low
  refine leads_branch (fun h => ?_) fun h => ?_
  · have zero : x.toNat = 0 := by
      rw [low] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    x_run code' 400
    refine scriptLeave (xs := []) (rest := rest) env site frame feed ?_ (by omega)
      (since.less (Nat.zero_le _)) from_ (by x_fact) (by x_fact)
      (made_short (by simp) (by rw [empty]; rfl) .nil)
    rw [readBytes, found, Option.bind_some, zero]
    exact ite_eq_left (Nat.zero_le _)
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => h (by rw [zero]; rfl)
  x_run code'
  obtain ⟨k, first, some, small, part⟩ : ∃ k, BitVec.setWidth 64 (if 5000000 <
      (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat)).toNat then 5000000#32
      else BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat)) = BitVec.ofNat 64 k ∧ 0 < k ∧
      k ≤ 5000000 ∧ (k = x.toNat ∨ k = 5000000 ∧ k < x.toNat) := by
    rw [low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split_ifs with big
    · exact ⟨5000000, rfl, by decide, le_refl _, .inr ⟨rfl, big⟩⟩
    · exact ⟨x.toNat, by rw [← low]; exact wide_short (by omega), pos, by omega, .inl rfl⟩
  rw [first, wide_short (n := x.toNat) (by omega)]
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    have got : H.Owned heap (r 4 - 4360#64) 4256 := taken_part stackTaken (by region)
    refine leads_since (H := H) (S := [(r 4 - 4360#64, 4256)]) (by simpa using got)
      (by region) fun now => ?_
    x_heap (leads_malloc (n := k) heaps (small := by unfold largeLimit; omega)
      (room := (room.still now).less (by unfold scriptRoom units; omega))) with q m2 same keeps grant
    have nonzero := grant.nonzero
    have code' := code .readScript
    x_run code'
    refine leads_branch (fun h => absurd h nonzero) fun _ => ?_
    x_run code' 175
    x_run code' 175
    x_run code' 175
    x_run code' 175
    have sum : 29#32 + BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 (k + 29) :=
      BitVec.eq_of_toNat_eq (by simp; omega)
    have sum' : BitVec.setWidth 64 (BitVec.ofNat 32 (k + 29)) = BitVec.ofNat 64 (k + 29) :=
      BitVec.eq_of_toNat_eq (by simp; omega)
    refine leads_branch (fun no => ?_) fun _ => ?_
    · rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at no
      omega
    x_run code' 175
    refine leads_pause (known := fun out => Changes [(o, 32)] m2 out ∧
      readLE out (o + 28#64) 4 = BitVec.ofNat 64 (k + 29) ∧ readLE out o 8 = q 0 ∧
      ParseHost p lib H fs kind v out)
      ⟨by region, by rw [sum, sum']; x_fact; rw [BitVec.ushiftRight_zero, wide_short (by omega)],
        by x_fact, env⟩ fun out ⟨stores, size', ptr, env⟩ => ?_
    have new := (unused_grant grant).since now
    have span := grant.span
    have one' := now.trans ((Since.grant grant).parts (T := [(r 4 - 4360#64, 4256)])
      (by simpa using by region)) (by simp) (by simpa using .inl .refl)
    have two' : Since H [] [(o, 32), (r 4 - 4360#64, 4256)] 0 m2 out :=
      .changes (by region) (by simpa using ⟨one'.owned taken, one'.owned got⟩)
    have step := (one'.parts (T := [(o, 32), (r 4 - 4360#64, 4256)])
      (by simpa using .inr .refl)).inside two' (by simp [Covered, Part.refl])
    have arg := step.copy (taken_part stackTaken (show Part (r 4 - 104#64, 8) _ by region))
      (by simpa using ⟨by region, by region⟩)
    have own := two'.owned grant.owned
    have offStack := new.apart stackTaken
    have offStream := new.apart feed.objectTaken
    have offBytes := new.apart feed.dataTaken
    have offPair := new.apart pair.taken
    have offObject := new.apart taken
    have total : Since H [] [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] k m out :=
      (since.trans step (by simp) (by
        simpa using ⟨.inl (.inr (.inl .refl)), .inl (.inr (.inr (by region)))⟩)).less
          (by unfold units; omega)
    refine scriptData (d := q 0) env site (step.owned stackTaken)
      (frame.copied (step.copy (taken_part stackTaken (by region))
        (by simpa using ⟨by region, by region⟩)))
      (feed.since step (by simpa using ⟨five, by region⟩) (by simpa using ⟨six, by region⟩))
      (pair.since step (by simpa using ⟨seven, by region⟩))
      (room.after step (by unfold scriptRoom units; omega)) found less some small part (by omega)
      total
      ⟨⟨Nat.mod_one _, span.1, fun i lt => (span.2 i lt).1⟩, span.1, fun i lt => (span.2 i lt).2⟩
      own offStack.symm offStream offBytes offPair (.inr (new.since since))
      (fun last enough more text => ?_) from_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try x_fact
    have same := more.copy (step.owned taken) (by simpa using ⟨five.symm, offObject, by region⟩)
    have count : (rest.take k).length = k := by simp; omega
    exact made_long (d := q 0) (by omega) (by x_fact) (by rw [count]; x_fact) text
      (by rw [count]; exact ⟨Nat.mod_one _, span.1, fun i lt => (span.2 i lt).1⟩)
      (by rw [count]; exact grant.fits) (by rw [count]; exact more.owned own)
      (by rw [count]; exact new.since since)
  · x_run code'
    refine leads_branch (fun no => absurd no (Nat.not_lt_zero _)) fun _ => ?_
    x_run code' 175
    refine leads_pause (known := fun out => Changes [(o + 28#64, 4)] heap out ∧
      readLE out (o + 28#64) 4 = BitVec.ofNat 64 k ∧ ParseHost p lib H fs kind v out)
      ⟨by region, by
        rw [wide_short (by omega)]
        x_fact
        rw [BitVec.ushiftRight_zero, wide_short (by omega)], env⟩
      fun out ⟨stores, size', env⟩ => ?_
    have step := Since.changes (H := H) stores (by simpa using taken_part taken (by region))
    have total : Since H [] [(a, 32), (o, 32), (r 4 - 4360#64, 4368)] k m out :=
      (since.trans step (by simp) (by simpa using .inl (.inr (.inl (by region))))).less (by omega)
    refine scriptData (d := o) env site (step.owned stackTaken)
      (frame.copied (changes_copy stores (by simpa using by region)))
      (feed.since step (by simpa using by region) (by simpa using by region))
      (pair.since step (by simpa using by region)) ((room.still step).less (by decide)) found less
      some small part (by omega) total ?_ (step.owned (taken_part taken (by region))) (by region)
      (by region) (by region) (by region) (.inl (by region)) (fun last enough more text => ?_)
      from_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try x_fact
    · exact owned_head object (by omega)
    · have same := more.copy (a := o + 28#64) (n := 4) (step.owned (taken_part taken (by region)))
        (by simpa using ⟨by region, by region, by region⟩)
      have count : (rest.take k).length = k := by simp; omega
      exact made_short (by omega) (by rw [count]; x_fact) text

set_option maxRecDepth 65536 in
/-- The script reader. -/
theorem leads_readScript (env : ParseHost p lib H fs kind v m)
    (site : ReaderSite p r w a b o size 4360 4368 32) (from_ : readLE m (r 4) 8 = w)
    (df : Forward r) (r6 : r 6 = o) (stackTaken : H.Owned m (r 4 - 4360#64) 4368)
    (feed : StreamAt (user p) H a b size bs m) (pair : PairAt (user p) H (r 7) a m)
    (taken : H.Owned m o 32) (empty : readLE m (o + 28#64) 4 = 0#64)
    (room : Room H m scriptRoom) :
    Leads p lib ⟨coreAMD64ReadScriptBase, r, f, m, fs⟩ (ScriptRead H r f m fs a b o size bs) := by
  subst r6
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  have code' := code .readScript
  x_run code'
  x_run code'
  x_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v w heap ∧
    readLE heap (r 4 - 104#64) 8 = r 7 ∧ readLE heap (r 4 - 112#64) 8 = 2140008#64 ∧
    Changes [(r 4 - 4360#64, 4368)] m heap ∧ ParseHost p lib H fs kind v heap)
    ⟨by constructor <;> x_fact, by x_fact, by x_fact, by region, env⟩
    fun m1 ⟨frame, slot, back, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using stackTaken)
  have empty : readLE m1 (r 6 + 28#64) 4 = 0#64 := by x_fact
  have low := now.owned stackTaken
  have target := pair.target
  have pair := pair.since now (by simpa using four)
  have feed := feed.since now (by simpa using one) (by simpa using two)
  have taken := now.owned taken
  have ⟨pairShown, pairTaken, _⟩ := pair
  x_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by x_side)) (room := (room.still now).less (by decide)))
    or (fun none _ thrown => .inr ⟨short_size none, thrown⟩)
    with x rest q m2 found less same step feed2 ⟨q0, limit⟩
  have frame : ReaderFrame r v w m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 6, 32), (r 4 - 4360#64, 4368)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have same := step.copy taken (by simpa using ⟨by region, by region⟩)
  have same' := step.copy (taken_part low (show Part (r 4 - 104#64, 8) _ by region))
    (by simpa using ⟨by region, by region⟩)
  refine scriptBody env site (step.owned low) (step.owned taken) frame feed2 (pair.since step
    (by simpa using ⟨by region, by region⟩)) ((room.still now).still step.free) found
    (size_takes found) limit
    (now'.trans step.free (by simp) ?_) from_ (by x_fact) (by x_fact)
    (by x_fact) (by x_fact) (by rw [q0]; exact BitVec.eq_of_toNat_eq (by simp)) (by x_fact)
    (by x_fact)
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    forall_eq_or_imp, forall_eq]
  exact ⟨.inl (.inl .refl), .inl (.inr (.inr (by region)))⟩

end BtcLean.Impl.ISA.X86.Parse
