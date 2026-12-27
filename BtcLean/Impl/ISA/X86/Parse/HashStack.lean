import BtcLean.Impl.ISA.X86.Parse.HashItem
import BtcLean.Impl.ISA.X86.Parse.ItemClose
import BtcLean.Impl.ISA.RV64.Parse.HashWitness

/-!
  # One witness stack of a transaction hash on x86-64

  Checked claims:
  * `itemLoop`: the loop of `SerializeTransaction` over the items of a stack
    hashes them all.
  * `stackSize`: it hashes the number of items of a stack.
  * `nextStack`: it goes on with the stack of the next input.
  * `stackHash`: one pass of the outer loop hashes the whole stack.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Given ItemAt Rows StackAt add_sub_cancel_word changes_parts
  more_rows next_room next_rows some_rows)
open BtcLean.Impl.ISA.RV64.Parse (elems_length encode_code item_length)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l b c last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {f : Flags} {x : CountedList UInt8}
  {xs : List (CountedList UInt8)} {wit : CountedList (CountedList UInt8)} {i n : Nat}
  {mark : Bool}

/-- The registers of the loop over the witness stacks. -/
structure StackRegs (i : Nat) (c : Word) (u : Nat → Word) : Prop where
  /-- The start of the inputs. -/
  u5 : u 5 = c
  /-- The number of the input. -/
  u13 : u 13 = BitVec.ofNat 64 i
  /-- The offset of the input. -/
  u14 : u 14 = BitVec.ofNat 64 (104 * i)

/-- What is left to hash is no longer than the message. -/
theorem HashBody.fits (s : HashBody p lib fs v h q r l m message left mark u heap) :
    left.length ≤ message.length := by
  obtain ⟨done, all, _⟩ := s.hashing.prior
  rw [← all, List.length_append]
  omega

/-- The loop over the items. -/
theorem itemLoop (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 32)
    (s : HashBody p lib fs v h q r l m message (encodeElems (x :: xs) ++ left) mark u heap)
    (rows : Rows (user p) (ItemAt (user p)) 24 b ((x :: xs).map Subtype.val) m)
    (room : b.toNat + 24 * (x :: xs).length < 2 ^ 63)
    (end_ : last = b + BitVec.ofNat 64 (24 * (x :: xs).length)) (regs : ItemRegs i b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 568#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 616#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      t.regs 13 = BitVec.ofNat 64 i ∧ t.regs 14 = BitVec.ofNat 64 (104 * i) := by
  have fits := s.fits
  rw [encodeElems, List.append_assoc, List.length_append] at fits
  have few : x.val.length < 2 ^ 32 := by
    have := (item_length x).2
    omega
  have short' : message.length < 2 ^ 63 := by omega
  induction xs generalizing x b u heap f fs with
  | nil =>
    refine (itemStep (left := left) sink short' few (by simpa [encodeElems] using s) rows.1
      regs).mono fun t done => ?_
    obtain ⟨at_, tls, s, regs⟩ := done
    rw [ite_eq_left (show last = b + 24#64 from end_)] at at_
    exact ⟨at_, tls, s, regs.u13, regs.u14⟩
  | cons y xs ih =>
    rw [encodeElems, List.append_assoc] at s
    refine (itemStep (left := encodeElems (y :: xs) ++ left) sink short' few s rows.1 regs).bind
      fun t done => ?_
    obtain ⟨pc, w, g, m1, fs1⟩ := t
    obtain ⟨at_, tls, s, regs⟩ := done
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at at_
    dsimp only at at_ tls s regs
    subst at_ tls
    have fits := s.fits
    rw [encodeElems, List.append_assoc, List.length_append] at fits
    refine ih s rows.2 (next_room room) (end_.trans ?_) regs ?_ ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · exact fits
    · have := (item_length y).2
      omega

set_option maxRecDepth 65536 in
/-- The step to the stack of the next input. -/
theorem nextStack (sink : HashSink p r q h 4312 m) (less : i < n)
    (small : c.toNat + 104 * n < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message left mark u heap)
    (given : Given (user p) 8 (r 7, 24)) (first : readLE m (r 7) 8 = c)
    (second : readLE m (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n))
    (u13 : u 13 = BitVec.ofNat 64 i) (u14 : u 14 = BitVec.ofNat 64 (104 * i)) :
    Leads p lib ⟨coreAMD64HashTxBase + 616#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if i + 1 < n then coreAMD64HashTxBase + 512#64
        else coreAMD64HashTxBase + 663#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      StackRegs (i + 1) c t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have u12 := s.u12
  have ⟨shown, fixed⟩ := given
  have header : Shown (reads p) 8 (r 7, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (r 7, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have first' : readLE heap (r 7) 8 = c := (given.first s.quiet 8 (by decide)).trans first
  have second' : readLE heap (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n) :=
    (given.field s.quiet 8 8 (by decide)).trans second
  have code' := s.hashing.env.code .hashTx
  x_run code'
  rw [add_sub_cancel_word, input_count (by omega), toNat_small (by omega : n < 2 ^ 64),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega : i + 1 < 2 ^ 64)]
  refine .done ⟨?_, rfl, s.moved fun j mem => ?_, ?_⟩
  · split <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  · refine ⟨by simp [put], by simp [put], ?_⟩
    simp [put, show 104 * (i + 1) = 104 * i + 104 by omega, BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The number of items of a stack. -/
theorem stackSize {a : Word} (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (few : wit.val.length < 2 ^ 32)
    (s : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat wit.val.length) ++ left) mark u heap)
    (given : Given (user p) 8 (c + BitVec.ofNat 64 (104 * i) + 80#64, 24))
    (start : readLE m (c + BitVec.ofNat 64 (104 * i) + 80#64) 8 = a)
    (stop : readLE m (c + BitVec.ofNat 64 (104 * i) + 80#64 + 8#64) 8 =
      a + BitVec.ofNat 64 (24 * wit.val.length))
    (room : 24 * wit.val.length < 2 ^ 63) (regs : StackRegs i c u) :
    Leads p lib ⟨coreAMD64HashTxBase + 512#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if a = a + BitVec.ofNat 64 (24 * wit.val.length)
        then coreAMD64HashTxBase + 616#64 else coreAMD64HashTxBase + 568#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      t.regs 13 = BitVec.ofNat 64 i ∧ t.regs 14 = BitVec.ofNat 64 (104 * i) ∧
      t.regs 5 = a + BitVec.ofNat 64 (24 * wit.val.length) ∧
      (a ≠ a + BitVec.ofNat 64 (24 * wit.val.length) → t.regs 15 = a) := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have ⟨u5, u13, u14⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have ⟨shown, fixed⟩ := given
  have count := item_count room
  have start' : readLE heap (c + BitVec.ofNat 64 (104 * i) + 80#64) 8 = a :=
    (given.first s.quiet 8 (by decide)).trans start
  have stop' : readLE heap (c + BitVec.ofNat 64 (104 * i) + 80#64 + 8#64) 8 =
      a + BitVec.ofNat 64 (24 * wit.val.length) :=
    (given.field s.quiet 8 8 (by decide)).trans stop
  generalize BitVec.ofNat 64 (104 * i) = o at u14 shown fixed given start stop start' stop' ⊢
  generalize BitVec.ofNat 64 (24 * wit.val.length) = z at count stop stop' ⊢
  have header : Shown (reads p) 8 (c + o + 80#64, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (c + o + 80#64, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  have moved : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat wit.val.length) ++ left) mark (put u 5 (c + o)) heap :=
    s.moved fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  x_run code'
  refine (moved.compact (n := wit.val.length) (back := 8540405#64) sink short (by region) ?flag
    ?link ?canonical ?df ?keeps (by x_fact) (by x_fact) ?length few).bind fun t done => ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case length =>
    simp only [put, add_sub_cancel_word]
    exact count
  obtain ⟨pc, w, g, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  subst at_ tls
  have w5 : w 5 = c + o := (kept 5 (by simp)).trans (by simp [put])
  have w13 : w 13 = BitVec.ofNat 64 i := (kept 13 (by simp)).trans (by simp [put, u13])
  have w14 : w 14 = o := (kept 14 (by simp)).trans (by simp [put, u14])
  have start'' : readLE m1 (c + o + 80#64) 8 = a := (given.first s.quiet 8 (by decide)).trans start
  have stop'' : readLE m1 (c + o + 80#64 + 8#64) 8 = a + z :=
    (given.field s.quiet 8 8 (by decide)).trans stop
  have code' := s.hashing.env.code .hashTx
  have after (z' : Nat → Word) (same : ∀ j ∈ [3, 4, 12, 13, 14, 48], z' j = w j) :
      HashBody p lib fs1 v h q r l m message left mark z' m1 ∧ z' 13 = BitVec.ofNat 64 i ∧
        z' 14 = o :=
    ⟨s.moved fun j mem => same j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega),
      (same 13 (by simp)).trans w13, (same 14 (by simp)).trans w14⟩
  have kept1 : ∀ j ∈ [3, 4, 12, 13, 14, 48], put (put w 5 (a + z)) 1 a j = w j := by
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  have kept2 : ∀ j ∈ [3, 4, 12, 13, 14, 48], put (put (put w 15 a) 5 (a + z)) 1 a j = w j := by
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  x_run code'
  refine leads_branch (fun empty => ?_) fun more => ?_
  · have ⟨body, x13, x14⟩ := after _ kept1
    exact .done ⟨(ite_eq_left empty).symm, rfl, body, x13, x14, by simp [put],
      fun differ => absurd empty differ⟩
  · x_run code' 568
    have ⟨body, x13, x14⟩ := after _ kept2
    exact .done ⟨(ite_eq_right more).symm, rfl, body, x13, x14, by simp [put],
      fun _ => by simp [put]⟩

/-- One witness stack. -/
theorem stackHash (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 32)
    (less : i < n) (small : c.toNat + 104 * n < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode wit ++ left) mark u heap)
    (row : StackAt (user p) (c + BitVec.ofNat 64 (104 * i) + 80#64) (wit.val.map Subtype.val) m)
    (given : Given (user p) 8 (r 7, 24)) (first : readLE m (r 7) 8 = c)
    (second : readLE m (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n)) (regs : StackRegs i c u) :
    Leads p lib ⟨coreAMD64HashTxBase + 512#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if i + 1 < n then coreAMD64HashTxBase + 512#64
        else coreAMD64HashTxBase + 663#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      StackRegs (i + 1) c t.regs := by
  have short' : message.length < 2 ^ 63 := by omega
  rw [show Codec.encode wit = CompactSize.encode (UInt64.ofNat wit.val.length) ++
    encodeElems wit.val from rfl, List.append_assoc] at s
  have few : wit.val.length < 2 ^ 32 := by
    have fits := s.fits
    have := elems_length (fun x => (item_length x).1) wit.val
    simp only [List.length_append] at fits
    omega
  obtain ⟨header, b, start, stop, room, rows⟩ := row
  rw [List.length_map] at stop room
  refine (stackSize sink short' few s header start stop (by omega) regs).bind fun t done => ?_
  obtain ⟨pc, w, g, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, w13, w14, w5, w15⟩ := done
  dsimp only at at_ tls s w13 w14 w5 w15
  subst tls
  cases found : wit.val with
  | nil =>
    rw [found] at s at_
    rw [ite_eq_left (by simp)] at at_
    subst at_
    exact nextStack sink less small s given first second w13 w14
  | cons x xs =>
    rw [found] at s rows room at_ w5 w15
    have differ : b ≠ b + BitVec.ofNat 64 (24 * (x :: xs).length) := fun eq =>
      some_rows (by decide) room eq.symm
    rw [ite_eq_right differ] at at_
    subst at_
    refine (itemLoop sink short s rows room rfl ⟨w15 differ, w5, w13, w14⟩).bind fun t done => ?_
    obtain ⟨pc, w', g', m2, fs2⟩ := t
    obtain ⟨at_, tls, s, x13, x14⟩ := done
    dsimp only at at_ tls s x13 x14
    subst at_ tls
    exact nextStack sink less small s given first second x13 x14

end BtcLean.Impl.ISA.X86.Parse
