import BtcLean.Impl.ISA.RV64.Parse.OpenSteps
import BtcLean.Impl.ISA.RV64.Parse.ReadInputs
import BtcLean.Impl.ISA.RV64.Parse.ReadOutputs
import BtcLean.Impl.ISA.RV64.Parse.TxStart

/-!
  # The calls for inputs and outputs in Core's transaction reader on RV64

  Checked claims:
  * `txInputs`: the reader of inputs fills the first vector on the stack.
  * `txOutputs`: the reader of outputs fills the second one.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open CoreSha (Back saved)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o h : Word}
  {size c n deep : Nat} {ver : UInt32} {bs rest rest' : List UInt8} {xs : List TxIn}
  {m heap out : Memory} {r u : Nat → Word}

/-- The place for a call that fills one of the vectors. -/
theorem TxSite.vector (site : TxSite p r a b size) (u2 : u 2 = r 2 - 368#64)
    (u10 : u 10 = r 10) (link : (u 1).toNat % 2 = 0) (far : deep = 4624 ∨ deep = 4592)
    (is : h = r 2 - 176#64 ∨ h = r 2 - 152#64) : ReaderSite p u a b h size deep 24 := by
  have ⟨_, stack, _, one, two, _, four, _, _, _, eight⟩ := site
  rcases is with rfl | rfl <;> rcases far with rfl | rfl <;>
    exact ⟨link, by rv_side, by rv_side, by rw [u2]; region, by rw [u2]; region,
      by rw [u2]; region, by rw [u2, u10]; region, by region, by region, by rw [u10]; region,
      by rwa [u10]⟩

/-- The ranges of the call are in use. -/
theorem TxMid.owns (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (u2 : u 2 = r 2 - 368#64)
    (u10 : u 10 = r 10) (far : deep = 4624 ∨ deep = 4592)
    (is : h = r 2 - 176#64 ∨ h = r 2 - 152#64) : ReaderOwns H u a b h size deep 24 heap := by
  have low := s.since.owned owns.stack
  have pair := s.since.owned owns.pair
  rcases is with rfl | rfl <;> rcases far with rfl | rfl <;>
    exact ⟨taken_part low (by rw [u2]; region), taken_part low (by region),
      s.since.owned owns.stream,
      s.since.owned owns.bytes, by rwa [u10]⟩

/-- The vector of inputs has arrived. -/
def TxInputs (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (heap : Memory) (back : Word) (t : State) : Prop :=
  (∃ y rest' d, Codec.decode (α := CountedList TxIn) rest = some (y, rest') ∧
    rest'.length ≤ rest.length ∧ t.pc = back ∧ t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧
    t.regs 8 = 1#64 ∧ Keeps [3, 4] t.regs r ∧
    TxMid p lib H cell kind v r m a b size o ver (c + cost 3 rest rest') rest' t.mem ∧
    OpenVector H inputLayout m (r 2 - 176#64) d y.val t.mem ∧
    Copy heap t.mem (r 2 - 368#64) (r 2 - 368#64) 192 ∧
    Copy heap t.mem (r 2 - 152#64) (r 2 - 152#64) 24) ∨
  (Codec.decode (α := CountedList TxIn) rest = none ∧ Thrown t)

/-- The call for the inputs. -/
theorem txInputs (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (first : readLE heap (r 2 - 176#64) 8 = 0#64) (last : readLE heap (r 2 - 168#64) 8 = 0#64)
    (stop : readLE heap (r 2 - 160#64) 8 = 0#64) (link : (u 1).toNat % 2 = 0)
    (u2 : u 2 = r 2 - 368#64) (u8 : u 8 = 1#64) (u10 : u 10 = r 10) (u11 : u 11 = r 2 - 176#64)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r)
    (room : Room H heap (2 * rest.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadInputsBase, u, heap⟩
      (TxInputs p lib H cell kind v r m a b size o ver c rest heap (u 1)) := by
  have env := s.env
  have ⟨host, _, _, _, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have site' := site.vector (deep := 4624) u2 u10 link (.inl rfl) (.inl rfl)
  have low := s.since.owned owns.stack
  have ⟨_, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have call := leads_readInputs env site' u11 (s.owns owns u2 u10 (.inl rfl) (.inl rfl)) s.feed
    (by rw [u10]; exact s.pair) first (by rv_fact) (by rv_fact) room
  refine (call.frozen keep).bind fun t ⟨done, frozen⟩ => .done ?_
  rcases done with ⟨y, rest', found, less, ⟨at_, top, held⟩, step, feed, d, opened⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨none, thrown⟩
  obtain ⟨pc, q, m1⟩ := t
  dsimp only at at_ top held step feed opened frozen
  subst at_
  change Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u at held
  rw [u2] at step
  have inside : Covered [(a, 32), (r 2 - 176#64, 24), (r 2 - 368#64 - 4624#64, 4624)]
      [(a, 32), (r 2 - 4992#64, 4992)] := by
    simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩
  refine .inl ⟨y, rest', d, found, less, rfl, by rv_fact, by rv_fact, by rv_fact,
    by dsimp only; rv_keeps, ?_,
    opened.before s.since, ?_, ?_⟩
  · exact s.next site owns step (env.frozen frozen) feed inside
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)

/-- The vector of outputs has arrived. The vector of inputs `xs` is still there. -/
def TxOutputs (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (xs : List TxIn) (d : Word) (heap : Memory) (back : Word) (t : State) :
    Prop :=
  (∃ y rest', Codec.decode (α := CountedList TxOut) rest = some (y, rest') ∧
    rest'.length ≤ rest.length ∧ t.pc = back ∧ t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧
    t.regs 8 = 1#64 ∧ Keeps [3, 4] t.regs r ∧
    TxMid p lib H cell kind v r m a b size o ver (c + cost 3 rest rest') rest' t.mem ∧
    OpenVector H inputLayout m (r 2 - 176#64) d xs t.mem ∧
    Made H (vectorLayout outputLayout) (Far H m d (104 * xs.length)) (r 2 - 152#64) y.val t.mem ∧
    Copy heap t.mem (r 2 - 368#64) (r 2 - 368#64) 192) ∨
  (Codec.decode (α := CountedList TxOut) rest = none ∧ Thrown t)

/-- The call for the outputs. -/
theorem txOutputs (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (ins : OpenVector H inputLayout m (r 2 - 176#64) d xs heap)
    (first : readLE heap (r 2 - 152#64) 8 = 0#64) (last : readLE heap (r 2 - 144#64) 8 = 0#64)
    (stop : readLE heap (r 2 - 136#64) 8 = 0#64) (link : (u 1).toNat % 2 = 0)
    (u2 : u 2 = r 2 - 368#64) (u8 : u 8 = 1#64) (u10 : u 10 = r 10) (u11 : u 11 = r 2 - 152#64)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r)
    (room : Room H heap (2 * rest.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadOutputsBase, u, heap⟩
      (TxOutputs p lib H cell kind v r m a b size o ver c rest xs d heap (u 1)) := by
  have env := s.env
  have ⟨host, _, _, _, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have site' := site.vector (deep := 4592) u2 u10 link (.inr rfl) (.inr rfl)
  have low := s.since.owned owns.stack
  have ⟨_, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have call := leads_readOutputs env site' u11 (s.owns owns u2 u10 (.inr rfl) (.inr rfl)) s.feed
    (by rw [u10]; exact s.pair) first (by rv_fact) (by rv_fact) room
  refine (call.frozen keep).bind fun t ⟨done, frozen⟩ => .done ?_
  rcases done with ⟨y, rest', found, less, ⟨at_, top, held⟩, step, feed, made⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨none, thrown⟩
  obtain ⟨pc, q, m1⟩ := t
  dsimp only at at_ top held step feed made frozen
  subst at_
  change Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u at held
  rw [u2] at step
  have inside : Covered [(a, 32), (r 2 - 152#64, 24), (r 2 - 368#64 - 4592#64, 4592)]
      [(a, 32), (r 2 - 4992#64, 4992)] := by
    simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩
  refine .inl ⟨y, rest', found, less, rfl, by rv_fact, by rv_fact, by rv_fact,
    by dsimp only; rv_keeps, ?_,
    ins.since step (step.copy (taken_part low (b := r 2 - 176#64) (k := 24) (by region))
      (by simpa using ⟨by region, by region, by region⟩)) ?_,
    made.away fun y own => own.elim (fun own => s.since.used y own (by simp [Outside]))
      fun hit => ins.block.taken.hit (r := (d, 104 * xs.length)) hit, ?_⟩
  · exact s.next site owns step (env.frozen frozen) feed inside
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun y hit => owns.stream.hit (r := (a, 32)) hit,
      fun y hit => (taken_part owns.stack (b := r 2 - 152#64) (k := 24) (by region)).hit
        (r := (r 2 - 152#64, 24)) hit,
      fun y hit => (taken_part owns.stack (b := r 2 - 368#64 - 4592#64) (k := 4592)
        (by region)).hit (r := (r 2 - 368#64 - 4592#64, 4592)) hit⟩
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)

end BtcLean.Impl.ISA.RV64.Parse
