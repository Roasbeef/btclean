import BtcLean.Impl.ISA.RV64.Parse.CopyWord

/-!
  # The constructor of a transaction in Core on RV64

  Checked claims:
  * `takeStart`: the constructor takes over the parts and clears the source.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The places of the constructor. The object is at A0 and the source at A1. -/
structure TakeSite (p : Permissions) (r : Nat → Word) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576)
  /-- The object. -/
  object : Owned p.readable p.writable 8 (r 10, 128)
  /-- The source. -/
  source : Owned p.readable p.writable 8 (r 11, 56)
  /-- The object is not on the stack. -/
  one : Apart (r 2 - 4576#64, 4576) (r 10, 128)
  /-- The source is not on the stack. -/
  two : Apart (r 2 - 4576#64, 4576) (r 11, 56)
  /-- The object is not the source. -/
  three : Apart (r 11, 56) (r 10, 128)

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}

/-- The words that the constructor clears. -/
def Cleared (a : Word) (heap : Memory) : Prop :=
  readLE heap a 8 = 0#64 ∧ readLE heap (a + 8#64) 8 = 0#64 ∧ readLE heap (a + 16#64) 8 = 0#64 ∧
    readLE heap (a + 24#64) 8 = 0#64 ∧ readLE heap (a + 32#64) 8 = 0#64 ∧
    readLE heap (a + 40#64) 8 = 0#64

/-- The registers and the frame of the constructor between two calls. -/
def TakeFrame (cell : Word) (r u : Nat → Word) (heap : Memory) : Prop :=
  (u 2 = r 2 - 48#64 ∧ u 8 = r 10 ∧ u 9 = cell ∧
    Keeps [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r) ∧
  readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 40#64) 8 = readLE heap cell 8

/-- The ranges that the constructor changes. -/
abbrev takeWrites (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 4576#64, 4576), (r 10, 121), (r 11, 56)]

/-- What holds between two calls of the constructor. -/
def Taking (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  TakeFrame cell r u heap ∧ HashEnv p lib cell heap ∧ Cleared (r 11) heap ∧
    Copy m heap (r 10) (r 11) 56 ∧ Changes (takeWrites r) m heap

set_option maxRecDepth 65536 in
/-- The constructor takes over the parts and clears the source. -/
theorem takeStart (env : HashEnv p lib cell m) (site : TakeSite p r) :
    Leads p lib ⟨coreRV64TakeTxBase, r, m⟩ fun t =>
      t.pc = coreRV64HasWitnessBase ∧ t.regs 1 = coreRV64TakeTxBase + 88#64 ∧ t.regs 10 = r 10 ∧
      Taking p lib cell r m t.regs t.mem := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have code' := env.code .takeTx
  rv_run code'
  refine .done ⟨rfl, by rv_fact; rfl, by rv_fact, ⟨⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, env,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ?_,
    by dsimp only [takeWrites]; region⟩
  dsimp only
  refine copy_word (n := 48) (copy_word (n := 40) (copy_word (n := 32) (copy_word (n := 24)
    (copy_word (n := 16) (copy_word (n := 8) (copy_word (n := 0) copy_zero ?_) ?_) ?_) ?_) ?_)
    ?_) ?_ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The constructor stores the flag for witness data. -/
theorem takeFlag {parts : Word → Prop} {tx : Tx} (site : TakeSite p r)
    (s : Taking p lib cell r m u heap) (u1 : u 1 = coreRV64TakeTxBase + 88#64) (u10 : u 10 = r 10)
    (raw : RawAt (shut p (Done parts (r 10) 56)) (r 10) tx heap)
    (gap : ∀ y, Hits (r 2 - 48#64 - 32#64, 32) y → ¬Done parts (r 10) 56 y) :
    Leads p lib ⟨coreRV64HasWitnessBase, u, heap⟩ fun t =>
      t.pc = coreRV64ComputeTxidBase ∧ t.regs 1 = coreRV64TakeTxBase + 102#64 ∧
      t.regs 10 = r 10 + 57#64 ∧ t.regs 11 = r 10 ∧ Taking p lib cell r m t.regs t.mem ∧
      readLE t.mem (r 10 + 56#64) 1 = (if tx.isSegWit then 1#64 else 0#64) ∧
      Changes [(r 2 - 80#64, 32), (r 10 + 56#64, 1)] heap t.mem := by
  obtain ⟨⟨⟨u2, u8, u9, kept⟩, s1, s8, s9, sg⟩, env, zeros, -⟩ := (id s)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, object, source, one, two, three⟩ := site
  rv_call leads_flagTx (tx := tx) env (raw := by rw [u10]; exact raw) (gap := by rw [u2, u10]; exact gap)
    with q out changes flag
  rw [u2] at changes
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := zeros
  have code' := env.code .takeTx
  rv_run code'
  refine leads_pause (known := fun last => Changes [(r 2 - 80#64, 32), (r 10 + 56#64, 1)] heap last ∧
    (readLE last (r 10 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64) ∧
    HashEnv p lib cell last) ⟨by region, ?_, env⟩ fun last ⟨all, stored, env⟩ => ?_
  · rv_fact
    split <;> rfl
  clear changes
  refine .done ⟨rfl, by rv_fact; rfl, by rv_fact, by rv_fact, ?_, stored, all⟩
  refine ⟨⟨⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, env,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ?_, ?_⟩
  · exact copy_trans (changes_copy all (by simpa using ⟨by region, by region⟩)) s.2.2.2.1
  · exact s.2.2.2.2.trans (changes_parts all (by
      simpa using ⟨.inl (by region), .inr (.inl (by region))⟩))

/-- What the second and the third call need. The bytes of `set` are finished. -/
structure TakeHash (p : Permissions) (r : Nat → Word) (set : Word → Prop) (o : Nat)
    (tx : Tx) (heap : Memory) : Prop where
  /-- The parts of the object. -/
  body : BodyAt (shut p set) (r 10) tx heap
  /-- The stack is not finished. -/
  one : ∀ y, Hits (r 2 - 48#64 - 4528#64, 4528) y → ¬set y
  /-- Neither is the place of the hash. -/
  two : ∀ y, Hits (r 10 + BitVec.ofNat 64 o, 32) y → ¬set y

set_option maxRecDepth 65536 in
/-- The constructor stores the hash without witness data. -/
theorem takeTxid {set : Word → Prop} {tx : Tx} (site : TakeSite p r)
    (s : Taking p lib cell r m u heap) (u1 : u 1 = coreRV64TakeTxBase + 102#64)
    (u10 : u 10 = r 10 + 57#64) (u11 : u 11 = r 10) (need : TakeHash p r set 57 tx heap)
    (short : (Codec.encode tx.body).length < 2 ^ 32) :
    Leads p lib ⟨coreRV64ComputeTxidBase, u, heap⟩ fun t =>
      t.pc = coreRV64ComputeWtxidBase ∧ t.regs 1 = coreRV64TakeTxBase + 112#64 ∧
      t.regs 10 = r 10 + 89#64 ∧ t.regs 11 = r 10 ∧ Taking p lib cell r m t.regs t.mem ∧
      Spells (r 10 + 57#64) tx.txid.bytes t.mem ∧
      Changes [(r 10 + 57#64, 32), (r 2 - 48#64 - 4528#64, 4528)] heap t.mem := by
  obtain ⟨⟨⟨u2, u8, u9, kept⟩, s1, s8, s9, sg⟩, env, zeros, -⟩ := (id s)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, object, source, one, two, three⟩ := site
  rv_call leads_txidTx (tx := tx) (set := set) env (body := by rw [u11]; exact need.body)
    (one := by rw [u2]; exact need.one) (two := by rw [u10]; exact need.two) (short := short)
    with q out changes ⟨_, text⟩
  rw [u2, u10] at changes
  rw [u10] at text
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := zeros
  have code' := env.code .takeTx
  rv_run code'
  refine .done ⟨rfl, by rv_fact; rfl, by rv_fact, by rv_fact, ?_, text, changes⟩
  refine ⟨⟨⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, env,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ?_, ?_⟩
  · exact copy_trans (changes_copy changes (by simpa using ⟨by region, by region⟩)) s.2.2.2.1
  · exact s.2.2.2.2.trans (changes_parts changes (by
      simpa using ⟨.inr (.inl (by region)), .inl (by region)⟩))

set_option maxRecDepth 65536 in
/-- The constructor stores the hash with witness data. -/
theorem takeWtxid {set : Word → Prop} {tx : Tx} (site : TakeSite p r)
    (s : Taking p lib cell r m u heap) (u1 : u 1 = coreRV64TakeTxBase + 112#64)
    (u10 : u 10 = r 10 + 89#64) (u11 : u 11 = r 10) (need : TakeHash p r set 89 tx heap)
    (known : BytesAt (shut p set) (r 10 + 57#64) tx.txid.bytes heap ∧
      (Codec.encode tx).length < 2 ^ 32) :
    Leads p lib ⟨coreRV64ComputeWtxidBase, u, heap⟩ fun t =>
      t.pc = coreRV64TakeTxBase + 112#64 ∧ Taking p lib cell r m t.regs t.mem ∧
      Spells (r 10 + 89#64) tx.wtxid.bytes t.mem ∧
      Changes [(r 10 + 89#64, 32), (r 2 - 48#64 - 4528#64, 4528)] heap t.mem := by
  obtain ⟨⟨⟨u2, u8, u9, kept⟩, s1, s8, s9, sg⟩, env, zeros, -⟩ := (id s)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, object, source, one, two, three⟩ := site
  rv_call leads_wtxidTx (tx := tx) (set := set) env (body := by rw [u11]; exact need.body)
    (known := by rw [u11]; exact known.1) (one := by rw [u2]; exact need.one)
    (two := by rw [u10]; exact need.two) (short := known.2) with q out changes ⟨_, text⟩
  rw [u2, u10] at changes
  rw [u10] at text
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := zeros
  refine .done ⟨rfl, ?_, text, changes⟩
  refine ⟨⟨⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, env,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ?_, ?_⟩
  · exact copy_trans (changes_copy changes (by simpa using ⟨by region, by region⟩)) s.2.2.2.1
  · exact s.2.2.2.2.trans (changes_parts changes (by
      simpa using ⟨.inr (.inl (by region)), .inl (by region)⟩))

set_option maxRecDepth 65536 in
/-- The constructor returns. -/
theorem takeEnd (site : TakeSite p r) (s : Taking p lib cell r m u heap) :
    Leads p lib ⟨coreRV64TakeTxBase + 112#64, u, heap⟩
      (Returned ⟨coreRV64TakeTxBase, r, m⟩ (takeWrites r) fun _ out => out = heap) := by
  have ⟨⟨⟨u2, u8, u9, kept⟩, s1, s8, s9, sg⟩, env, zeros, copied, since⟩ := s
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have code' := env.code .takeTx
  rv_run code'
  rv_run code'
  rv_return

end BtcLean.Impl.ISA.RV64.Parse
