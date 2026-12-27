import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # Bytes for a new witness item in Core on RV64

  Checked claims:
  * `leads_growBytes`: `vector<unsigned char>::_M_default_append` on an empty
    vector gives it a new block of the requested size.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

/-- The vector at `o` has a new block of `n` bytes at `d`. -/
structure ItemBlock {p : Permissions} (H : Heap (Data p)) (m : Memory) (o d : Word) (n : Nat)
    (heap : Memory) : Prop where
  /-- The start. -/
  first : readLE heap o 8 = d
  /-- The end. -/
  last : readLE heap (o + 8#64) 8 = d + BitVec.ofNat 64 n
  /-- The end of the block. -/
  stop : readLE heap (o + 16#64) 8 = d + BitVec.ofNat 64 n
  /-- The block. -/
  block : RowBlock H m d n heap

/-- The saved registers of the function. -/
structure BytesFrame (r : Nat → Word) (v : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = v

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v o : Word}
  {n : Nat} {m : Memory} {r u : Nat → Word}

/-- The frame keeps its values with its bytes. -/
theorem BytesFrame.copy {heap out : Memory} (h : BytesFrame r v heap)
    (same : Copy heap out (r 2 - 96#64) (r 2 - 96#64) 96) : BytesFrame r v out := by
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := h
  constructor <;> rv_fact

/-- The outcome on an empty vector. -/
abbrev BytesGrown (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (o : Word) (n : Nat) :
    State → Prop :=
  Handed H ⟨coreRV64GrowBytesBase, r, m⟩ [(o, 24), (r 2 - 4192#64, 4192)] fun _ heap =>
    Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m heap ∧ ∃ d, ItemBlock H m o d n heap

set_option maxRecDepth 65536 in
/-- The stores to the header and the return. -/
private theorem growBytesEnd {d : Word} {heap : Memory} (env : ParseHost p lib H cell kind v heap)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (object : Owned p.readable p.writable 8 (o, 24)) (gap : Apart (r 2 - 4192#64, 4192) (o, 24))
    (taken : H.Owned m o 24) (frame : BytesFrame r v heap)
    (since : Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m heap)
    (block : RowBlock H m d n heap) (u2 : u 2 = r 2 - 96#64)
    (u9 : u 9 = o) (u18 : u 18 = 0#64) (u19 : u 19 = cell) (u20 : u 20 = d) (u21 : u 21 = 0#64)
    (u22 : u 22 = BitVec.ofNat 64 n) (u23 : u 23 = BitVec.ofNat 64 n)
    (kept : Keeps [3, 4, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64GrowBytesBase + 124#64, u, heap⟩ (BytesGrown H r m o n) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  have code' := code .growBytes
  rv_run code' 148
  rv_run code' 148
  rv_run code' 148
  refine leads_pause (known := fun out => Changes [(o, 24)] heap out ∧ readLE out o 8 = d ∧
    readLE out (o + 8#64) 8 = d + BitVec.ofNat 64 n ∧
    readLE out (o + 16#64) 8 = d + BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact; exact BitVec.add_comm _ _,
      by rv_fact; exact BitVec.add_comm _ _, env⟩ fun out ⟨stores, first, last, stop, env⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using since.owned taken)
  have all := since.after step (by simp [Covered, Part.refl])
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := frame
  have code' := env.code .growBytes
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by simp only [↓readPut]) (by rv_keeps) all.keeps
    ⟨all, d, first, last, stop, block.since step⟩

set_option maxRecDepth 65536 in
/-- The function on an empty vector, up to its test of the size. -/
private theorem growBytesStart (env : ParseHost p lib H cell kind v m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (some : 0 < n) (small : n ≤ largeLimit)
    (r10 : r 10 = o) (r11 : r 11 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreRV64GrowBytesBase, r, m⟩ fun t => t.pc = coreRV64GrowBytesBase + 38#64 ∧
      BytesFrame r v t.mem ∧ Since H [] [(r 2 - 4192#64, 4192)] 0 m t.mem ∧
      ParseHost p lib H cell kind v t.mem ∧ t.regs 2 = r 2 - 96#64 ∧ t.regs 10 = o ∧
      t.regs 11 = BitVec.ofNat 64 n ∧ t.regs 19 = cell ∧
      Keeps [3, 4, 24, 25, 26, 27] t.regs r := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  have bound : n ≤ 268435456 := small
  have code' := code .growBytes
  rv_run code'
  refine leads_branch (fun no => absurd (ofNat_zero (by omega) no) (by omega)) fun _ => ?_
  refine leads_pause (known := fun heap => BytesFrame r v heap ∧
    Changes [(r 2 - 4192#64, 4192)] m heap ∧ ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, env⟩ fun m1 ⟨frame, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using stackTaken)
  exact .done ⟨rfl, frame, now, env, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

/-- Stores to the new block and below the frame. -/
private theorem bytes_step {S : List (Word × Nat)} {d : Word} {m2 out : Memory}
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (frame : BytesFrame r v m2)
    (before : Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m m2)
    (block : RowBlock H m d n m2) (changes : Changes S m2 out)
    (inside : ∀ s ∈ S, Part s (d, n) ∨ Part s (r 2 - 4192#64, 4096)) :
    Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m out ∧ RowBlock H m d n out ∧
      BytesFrame r v out := by
  have wide : Changes [(d, n), (r 2 - 4192#64, 4096)] m2 out :=
    changes_parts changes fun s mem => (inside s mem).elim (fun part => ⟨_, .head _, part⟩)
      fun part => ⟨_, .tail _ (.head _), part⟩
  have step := Since.changes (H := H) wide (by
    simpa using ⟨block.taken, before.owned (taken_part stackTaken (by region))⟩)
  refine ⟨(before.trans step (by simp) ?_).less (by omega), block.since step, frame.copy ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr block.fresh, .inl ⟨_, .inr rfl, by region⟩⟩
  · exact changes_copy wide (by
      simpa using ⟨block.apart (taken_part stackTaken (by region)), by region⟩)

set_option maxRecDepth 65536 in
/-- The call that clears the block after its first byte. -/
private theorem growBytesZeros {m2 : Memory} {d : Word} (env : ParseHost p lib H cell kind v m2)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (object : Owned p.readable p.writable 8 (o, 24)) (gap : Apart (r 2 - 4192#64, 4192) (o, 24))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (taken : H.Owned m o 24)
    (some : 1 < n) (small : n ≤ largeLimit) (frame : BytesFrame r v m2)
    (before : Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m m2)
    (block : RowBlock H m d n m2) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = BitVec.ofNat 64 n)
    (u9 : u 9 = o) (u10 : u 10 = d) (u18 : u 18 = 0#64) (u19 : u 19 = cell) (u20 : u 20 = d)
    (u21 : u 21 = 0#64) (u22 : u 22 = BitVec.ofNat 64 n) (u23 : u 23 = BitVec.ofNat 64 n)
    (kept : Keeps [3, 4, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64GrowBytesBase + 112#64, u, m2⟩ (BytesGrown H r m o n) := by
  have ⟨host, _, _, _, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have bound : n ≤ 268435456 := small
  have owned := block.owned
  have fits := block.low
  have clear : Apart (r 2 - 4192#64, 4192) (d, n) := (block.apart stackTaken).symm
  have code' := env.code .growBytes
  rv_run code'
  have less : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_sub_cancel]
    exact BitVec.add_zero _
  have rest : Owned p.readable p.writable 1 (d + 1#64, n - 1) :=
    owned_slice owned (o := 1) (by omega)
  have inner : Part (d + 1#64, n - 1) (d, n) := part_slice (o := 1) (by omega)
  have clear' : Apart (r 2 - 4192#64, 4192) (d + 1#64, n - 1) := clear.mono_right inner
  rw [less]
  rv_call (leads_fill (n := n - 1) bytes (small := by omega)) with w m4 fresh filled
  obtain ⟨since, block, frame⟩ := bytes_step stackTaken frame before block fresh
    (by simpa using ⟨.inl inner, .inr (by region)⟩)
  exact growBytesEnd env link stack object gap taken frame since block (by rv_fact)
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The function from the new block to the stores. -/
private theorem growBytesFill {m2 : Memory} {q : Nat → Word}
    (env : ParseHost p lib H cell kind v m2) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (object : Owned p.readable p.writable 8 (o, 24)) (gap : Apart (r 2 - 4192#64, 4192) (o, 24))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (taken : H.Owned m o 24)
    (some : 0 < n) (small : n ≤ largeLimit) (frame : BytesFrame r v m2)
    (before : Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m m2)
    (block : RowBlock H m (q 10) n m2) (u2 : q 2 = r 2 - 96#64) (u8 : q 8 = BitVec.ofNat 64 n)
    (u9 : q 9 = o) (u18 : q 18 = 0#64) (u19 : q 19 = cell) (u21 : q 21 = 0#64)
    (u22 : q 22 = BitVec.ofNat 64 n) (u23 : q 23 = BitVec.ofNat 64 n)
    (kept : Keeps [3, 4, 24, 25, 26, 27] q r) :
    Leads p lib ⟨coreRV64GrowBytesBase + 98#64, q, m2⟩ (BytesGrown H r m o n) := by
  have ⟨host, _, _, _, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have bound : n ≤ 268435456 := small
  have num : (BitVec.ofNat 64 n).toNat = n := toNat_small (by omega)
  have one : Owned p.readable p.writable 1 (q 10, 1) := by
    simpa using owned_slice block.owned (o := 0) (k := 1) (by omega)
  have code' := env.code .growBytes
  rv_run code'
  refine leads_pause (known := fun out => Changes [(q 10, 1)] m2 out ∧
    ParseHost p lib H cell kind v out) ⟨by region, env⟩ fun out ⟨stores, env⟩ => ?_
  obtain ⟨since, block, frame⟩ := bytes_step stackTaken frame before block stores (by
    simpa using .inl (by simpa using part_slice (a := q 10) (o := 0) (k := 1) (n := n) some))
  by_cases single : n = 1
  · subst single
    rw [ite_eq_left rfl]
    exact growBytesEnd env link stack object gap taken frame since block (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)
  · rw [ite_eq_right fun eq => single (by
      have := congrArg BitVec.toNat eq
      rw [num] at this
      exact this)]
    exact growBytesZeros env link stack object gap stackTaken taken (by omega) small frame since
      block (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The function from its test of the size to the stores. -/
private theorem growBytesBody {m1 : Memory} (env : ParseHost p lib H cell kind v m1)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (object : Owned p.readable p.writable 8 (o, 24)) (gap : Apart (r 2 - 4192#64, 4192) (o, 24))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (taken : H.Owned m o 24)
    (first : readLE m1 o 8 = 0#64) (last : readLE m1 (o + 8#64) 8 = 0#64)
    (stop : readLE m1 (o + 16#64) 8 = 0#64) (some : 0 < n) (small : n ≤ largeLimit)
    (frame : BytesFrame r v m1) (now : Since H [] [(r 2 - 4192#64, 4192)] 0 m m1)
    (u2 : u 2 = r 2 - 96#64) (u10 : u 10 = o) (u11 : u 11 = BitVec.ofNat 64 n)
    (u19 : u 19 = cell) (kept : Keeps [3, 4, 24, 25, 26, 27] u r) (room : Room H m1 (units n)) :
    Leads p lib ⟨coreRV64GrowBytesBase + 38#64, u, m1⟩ (BytesGrown H r m o n) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  have bound : n ≤ 268435456 := small
  have num : (BitVec.ofNat 64 n).toNat = n := toNat_small (by omega)
  have code' := code .growBytes
  rv_run code'
  refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
  rv_run code'
  have half : (18446744073709551615#64 >>> 1).toNat = 9223372036854775807 := by decide
  refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
  rv_run code'
  rv_heap (leads_new (n := n) heaps) with q m2 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have g := grant_parts (T := [(r 2 - 4192#64, 4096)]) ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    (by simpa using by region)
  have grant := grant_parts (T := [(r 2 - 4192#64, 4192)]) g (by simpa using by region)
  have new := unused_grant grant
  clear g1 g2 g3 g4 g5 g6 g7 g8 g9
  have block := RowBlock.granted env.low now grant some
  have frame := frame.copy ((Since.grant g).copy (a := r 2 - 96#64) (n := 96)
    (now.owned (taken_part stackTaken (by region))) (by simpa using by region))
  have before : Since H [] [(o, 24), (r 2 - 4192#64, 4192)] (units n) m m2 :=
    ((now.after (.grant grant) (by simp [Covered, Part.refl])).parts
      (by simp [Part.refl])).less (by omega)
  exact growBytesFill env link stack object gap stackTaken taken some small frame before block
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_keeps)

/-- `vector<unsigned char>::_M_default_append` on an empty vector. -/
theorem leads_growBytes (env : ParseHost p lib H cell kind v m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192))
    (object : Owned p.readable p.writable 8 (o, 24)) (gap : Apart (r 2 - 4192#64, 4192) (o, 24))
    (stackTaken : H.Owned m (r 2 - 4192#64) 4192) (taken : H.Owned m o 24)
    (first : readLE m o 8 = 0#64) (last : readLE m (o + 8#64) 8 = 0#64)
    (stop : readLE m (o + 16#64) 8 = 0#64) (some : 0 < n) (small : n ≤ largeLimit)
    (r10 : r 10 = o) (r11 : r 11 = BitVec.ofNat 64 n) (room : Room H m (units n)) :
    Leads p lib ⟨coreRV64GrowBytesBase, r, m⟩ (BytesGrown H r m o n) := by
  refine (growBytesStart env stack stackTaken some small r10 r11).bind fun t done => ?_
  obtain ⟨_, u, m1⟩ := t
  obtain ⟨pc, frame, now, env, u2, u10, u11, u19, kept⟩ := done
  dsimp only at pc frame now env u2 u10 u11 u19 kept
  subst pc
  have header := now.copy taken (by simpa using gap)
  exact growBytesBody env link stack object gap stackTaken taken (by rv_fact) (by rv_fact)
    (by rv_fact) some small frame now u2 u10 u11 u19 kept (room.still now)

end BtcLean.Impl.ISA.RV64.Parse
