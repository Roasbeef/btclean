import BtcLean.Impl.ISA.RV64.EngineFields

/-!
  # Allocating the script pair in the RV64 Go constructor

  The constructor checks CLEANSTACK and SIGPUSHONLY before testing
  for P2SH. A locking script whose length differs from 23 cannot have
  the required template. This covers both P2SH settings.

  Checked claims:
  * With those two flags clear and a length other than 23 the next
    allocation requests the linked two-element script array.
  * The caller arguments and local engine pointer survive the request.
  * The type descriptor reports a 48-byte allocation.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r args : Nat → Word} {m : Memory}
  {sp vm script len cap : Word}

private theorem pairCall (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (access : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (flag : DataAccess p.readable vm 4)
    (dst : r 5 = vm)
    (short : readLE m (sp + 216) 8 ≠ 23) (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 488, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64NewEngineBase + 682 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptPairTypeBase ∧ t.mem = m) := by
  rv_block mapped
  rw [dst]
  refine ⟨flag, ?_⟩
  split
  · rv_block mapped
    simp only [stack]
    iterate 2 refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
    change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
    rv_block jump
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩
  rv_block mapped
  simp only [stack]
  refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [bne_iff_ne, BitVec.add_neg_eq_sub, ne_eq, BitVec.sub_eq_iff_eq_add]
    exact short)]
  rv_block mapped
  simp only [stack]
  refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

/-- The constructor leaves the engine pointer in a local slot when
it requests the array of script headers. -/
def PairRequest (m : Memory) (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64NewEngineBase + 682 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = btcdRV64ScriptPairTypeBase ∧
  t.mem = storeLE 8 m (sp + 192) vm

/-- With CLEANSTACK and SIGPUSHONLY off, every length other than 23
reaches the allocation of the script pair, regardless of P2SH. -/
theorem requestPair (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (access : Span p.readable sp 296) (write : Span p.writable sp 296)
    (top : sp.toNat % 8 = 0) (flag : DataAccess p.readable vm 4)
    (clean : r 6 &&& 32 = 0) (push : r 6 &&& 1024 = 0)
    (short : readLE m (sp + 216) 8 ≠ 23) (stack : r 2 = sp) (dst : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 374, r, m⟩ (PairRequest m sp vm (r 27)) := by
  rv_block mapped
  rw [clean, ite_eq_left (by decide)]
  rv_block mapped
  simp only [stack, dst, store64]
  refine ⟨Spend.rvSlot write top (by decide) (by decide) (by decide), ?_⟩
  have localWrite : Framed m (storeLE 8 m (sp + 192) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := localWrite.mapped safe mapped
  rv_block current
  rw [push, ite_eq_left (by decide)]
  refine pairCall (r := put (put r 8 0) 6 0) current ex (localWrite.mapped jumpSafe jump)
    jumpEx access top flag dst ?_ stack
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact short

/-- The local engine pointer is readable alongside the original
constructor arguments at the second allocation. -/
theorem PairRequest.saved {t : State} {g : Word} (h : PairRequest m sp vm g t)
    (saved : Spills m sp args script len cap) :
    readLE t.mem (sp + 192) 8 = vm ∧ Spills t.mem sp args script len cap := by
  rw [h.2.2.2.2.2]
  refine ⟨Scan.read_eight .., ?_⟩
  constructor <;> simp (disch := decide) only [DisjointRead.read_field]
  exacts [saved.link, saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk,
    saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache,
    saved.hashCache, saved.amount, saved.itab, saved.fetcher]

/-- The mapped type describes a 48-byte object containing the two
three-word slice headers. -/
theorem PairRequest.size {t : State} {g : Word} (h : PairRequest m sp vm g t)
    (descriptor : Mapped btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType t.mem) :
    readLE t.mem (t.regs 10) 8 = 48 := by
  have obs := Text.readText (by decide +kernel) descriptor 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [h.2.2.2.2.1, obs]
  decide +kernel

end BtcLean.Impl.ISA.RV64.NewEngine
