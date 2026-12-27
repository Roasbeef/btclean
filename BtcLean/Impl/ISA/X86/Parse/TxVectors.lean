import BtcLean.Impl.ISA.RV64.Parse.OpenSteps
import BtcLean.Impl.ISA.X86.Parse.ReadInputs
import BtcLean.Impl.ISA.X86.Parse.ReadOutputs
import BtcLean.Impl.ISA.X86.Parse.TxMid

/-!
  # The two vectors of a transaction on x86-64

  The reader of a transaction calls the readers of the inputs and of the outputs
  with vectors on its own stack.

  Checked claims:
  * `txInputs`: the call for the inputs leaves the decoded inputs in the first
    vector.
  * `txOutputs`: the call for the outputs leaves the finished outputs in the
    second vector.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt PairAt OpenVector Made Far inputLayout
  outputLayout vectorLayout scriptRoom cost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q h d : Word}
  {size c n deep full : Nat} {ver : UInt32} {bs rest : List UInt8} {xs : List TxIn}
  {m heap : Memory} {r u : Nat → Word} {f g : Flags}

/-- The place for a call that fills one of the vectors. -/
theorem TxSite.vector (site : TxSite p r l a b size) {w : Word} (link : Canonical w)
    (u4 : u 4 = r 4 - 320#64) (u7 : u 7 = r 7)
    (far : deep = 4504 ∧ full = 4512 ∨ deep = 4472 ∧ full = 4480)
    (is : h = r 4 - 120#64 ∨ h = r 4 - 96#64) : ReaderSite p u w a b h size deep full 24 := by
  have ⟨_, stack, _, one, two, _, four, _, _, _, eight⟩ := site
  have part : Part (u 4 - BitVec.ofNat 64 deep, full) (r 4 - 4920#64, 4928) := by
    rcases far with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [u4] <;> region
  have own : Part (h, 24) (r 4 - 4920#64, 4928) := by
    rcases is with rfl | rfl <;> region
  have low : Owned (reads p) (writes p) 16 (u 4 - BitVec.ofNat 64 deep, full) := by
    rcases far with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [u4] <;> region
  have object : Owned (reads p) (writes p) 8 (h, 24) := by
    rcases is with rfl | rfl <;> region
  have apart : Apart (u 4 - BitVec.ofNat 64 deep, full) (h, 24) := by
    rcases is with rfl | rfl <;> rcases far with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [u4] <;> region
  exact ⟨link, low, object, one.mono part, two.mono part, apart, by rw [u7]; exact four.mono part,
    one.mono own, two.mono own, by rw [u7]; exact four.mono own, by rw [u7]; exact eight⟩

/-- The ranges of the call are in use. -/
theorem TxMid.owns (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m) (u4 : u 4 = r 4 - 320#64)
    (u7 : u 7 = r 7) (far : deep = 4504 ∧ full = 4512 ∨ deep = 4472 ∧ full = 4480)
    (is : h = r 4 - 120#64 ∨ h = r 4 - 96#64) : ReaderOwns H u a b h size deep full 24 heap := by
  have low := s.since.owned owns.stack
  have pair := s.since.owned owns.pair
  have part : Part (u 4 - BitVec.ofNat 64 deep, full) (r 4 - 4920#64, 4928) := by
    rcases far with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [u4] <;> region
  have own : Part (h, 24) (r 4 - 4920#64, 4928) := by
    rcases is with rfl | rfl <;> region
  exact ⟨taken_part low part, taken_part low own, s.since.owned owns.stream,
    s.since.owned owns.bytes, by rwa [u7]⟩

/-- The vector of inputs has arrived. -/
def TxInputs (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (heap : Memory) (back : Word) (u : Nat → Word) (t : State) : Prop :=
  (∃ y rest' d, Codec.decode (α := CountedList TxIn) rest = some (y, rest') ∧
    rest'.length ≤ rest.length ∧ t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧
    t.regs 3 = u 3 ∧ Forward t.regs ∧
    TxMid p lib H fs kind v l r m a b size q ver (c + cost 3 rest rest') rest' t.mem ∧
    OpenVector H inputLayout m (r 4 - 120#64) d y.val t.mem ∧
    Copy heap t.mem (r 4 - 96#64) (r 4 - 96#64) 24 ∧
    Copy heap t.mem (r 4 - 224#64) (r 4 - 224#64) 32) ∨
  (Codec.decode (α := CountedList TxIn) rest = none ∧ Thrown t)

/-- The call for the inputs. -/
theorem txInputs (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (first : readLE heap (r 4 - 120#64) 8 = 0#64) (last : readLE heap (r 4 - 112#64) 8 = 0#64)
    (stop : readLE heap (r 4 - 104#64) 8 = 0#64) (link : Canonical (readLE heap (u 4) 8))
    (u4 : u 4 = r 4 - 320#64) (u7 : u 7 = r 7) (u6 : u 6 = r 4 - 120#64) (df : Forward u)
    (room : Room H heap (2 * rest.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadInputsBase, u, g, heap, fs⟩
      (TxInputs p lib H fs kind v l r m a b size q ver c rest heap (readLE heap (u 4) 8) u) := by
  have env := s.env
  have ⟨host, _, _, _, _, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have site' := site.vector (deep := 4504) (full := 4512) link u4 u7 (.inl ⟨rfl, rfl⟩) (.inl rfl)
  have low := s.since.owned owns.stack
  have pair := s.pair
  rw [← u7] at pair
  have call := leads_readInputs (f := g) env site' rfl df u6
    (s.owns owns u4 u7 (.inl ⟨rfl, rfl⟩) (.inl rfl)) s.feed pair first
    (by rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega])
    (by rwa [show r 4 - 120#64 + 16#64 = r 4 - 104#64 by bv_omega]) room
  refine (call.frozen keep).bind fun t ⟨done, frozen⟩ => .done ?_
  rcases done with ⟨y, rest', found, less, back, step, feed, d, opened⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨none, thrown⟩
  obtain ⟨pc, w, g1, m1, f1⟩ := t
  have ⟨at_, top, held, tls, forward⟩ := back
  dsimp only at at_ top held tls forward step feed opened frozen
  subst at_ tls
  have sone := site.one
  have inside : Covered [(a, 32), (r 4 - 120#64, 24), (r 4 - 320#64 - 4504#64, 4512)]
      [(a, 32), (r 4 - 4824#64, 4832)] := by
    simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩
  rw [u4] at step
  refine .inl ⟨y, rest', d, found, less, rfl, rfl, ?_, held 3 (by decide), forward, ?_,
    opened.before s.since, ?_, ?_⟩
  · dsimp only
    rw [top, u4]
    bv_omega
  · exact s.next site owns step (env.frozen frozen) feed inside
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)

/-- The vector of outputs has arrived. The vector of inputs `xs` is still there. -/
def TxOutputs (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (xs : List TxIn) (d : Word) (heap : Memory) (back : Word)
    (u : Nat → Word) (t : State) : Prop :=
  (∃ y rest', Codec.decode (α := CountedList TxOut) rest = some (y, rest') ∧
    rest'.length ≤ rest.length ∧ t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧
    t.regs 3 = u 3 ∧ Forward t.regs ∧
    TxMid p lib H fs kind v l r m a b size q ver (c + cost 3 rest rest') rest' t.mem ∧
    OpenVector H inputLayout m (r 4 - 120#64) d xs t.mem ∧
    Made H (vectorLayout outputLayout) (Far H m d (104 * xs.length)) (r 4 - 96#64) y.val t.mem ∧
    Copy heap t.mem (r 4 - 224#64) (r 4 - 224#64) 32) ∨
  (Codec.decode (α := CountedList TxOut) rest = none ∧ Thrown t)

/-- The call for the outputs. -/
theorem txOutputs (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (ins : OpenVector H inputLayout m (r 4 - 120#64) d xs heap)
    (first : readLE heap (r 4 - 96#64) 8 = 0#64) (last : readLE heap (r 4 - 88#64) 8 = 0#64)
    (stop : readLE heap (r 4 - 80#64) 8 = 0#64) (link : Canonical (readLE heap (u 4) 8))
    (u4 : u 4 = r 4 - 320#64) (u7 : u 7 = r 7) (u6 : u 6 = r 4 - 96#64) (df : Forward u)
    (room : Room H heap (2 * rest.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadOutputsBase, u, g, heap, fs⟩
      (TxOutputs p lib H fs kind v l r m a b size q ver c rest xs d heap
        (readLE heap (u 4) 8) u) := by
  have env := s.env
  have ⟨host, _, _, _, _, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have site' := site.vector (deep := 4472) (full := 4480) link u4 u7 (.inr ⟨rfl, rfl⟩) (.inr rfl)
  have low := s.since.owned owns.stack
  have pair := s.pair
  rw [← u7] at pair
  have call := leads_readOutputs (f := g) env site' rfl df u6
    (s.owns owns u4 u7 (.inr ⟨rfl, rfl⟩) (.inr rfl)) s.feed pair first
    (by rwa [show r 4 - 96#64 + 8#64 = r 4 - 88#64 by bv_omega])
    (by rwa [show r 4 - 96#64 + 16#64 = r 4 - 80#64 by bv_omega]) room
  refine (call.frozen keep).bind fun t ⟨done, frozen⟩ => .done ?_
  rcases done with ⟨y, rest', found, less, back, step, feed, made⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨none, thrown⟩
  obtain ⟨pc, w, g1, m1, f1⟩ := t
  have ⟨at_, top, held, tls, forward⟩ := back
  dsimp only at at_ top held tls forward step feed made frozen
  subst at_ tls
  have sone := site.one
  have inside : Covered [(a, 32), (r 4 - 96#64, 24), (r 4 - 320#64 - 4472#64, 4480)]
      [(a, 32), (r 4 - 4824#64, 4832)] := by
    simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩
  rw [u4] at step
  have header : Copy heap m1 (r 4 - 120#64) (r 4 - 120#64) 24 :=
    step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)
  refine .inl ⟨y, rest', found, less, rfl, rfl, ?_, held 3 (by decide), forward, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [top, u4]
    bv_omega
  · exact s.next site owns step (env.frozen frozen) feed inside
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
      (by simpa using ⟨by region, by region, by region⟩)
  · exact ins.since step header (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun y hit => owns.stream.hit (r := (a, 32)) hit,
        fun y hit => (taken_part owns.stack (b := r 4 - 96#64) (k := 24) (by region)).hit
          (r := (r 4 - 96#64, 24)) hit,
        fun y hit => (taken_part owns.stack (b := r 4 - 320#64 - 4472#64) (k := 4480)
          (by region)).hit (r := (r 4 - 320#64 - 4472#64, 4480)) hit⟩)
  · exact made.away fun y own => own.elim (fun own => s.since.used y own (by simp [Outside]))
      fun hit => ins.block.taken.hit (r := (d, 104 * xs.length)) hit
  · exact step.copy (taken_part low (by region)) (by simpa using ⟨by region, by region, by region⟩)

end BtcLean.Impl.ISA.X86.Parse
