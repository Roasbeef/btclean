import BtcLean.Impl.ISA.Symbolic.Sum
import BtcLean.Impl.ISA.X86.Chain.IndexTotal
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The work of the new entry in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_sum`: the function writes the work of the branch with the new entry. An empty branch
    has no work.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus.Pow (blockProof coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  entryParts EntryRun EntryLinked leads_pause handed_back Handed Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The loop that adds the work of the block to the work below. -/
private theorem sum_loop {start : Memory} {post : State → Prop} {i k : Nat}
    (host : Host p lib fs) (code : Linked p CoreIndexAMD64.image heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4568))
    (regs : LateRegs M z r u) (u8 : u 8 = r 4 - 72#64)
    (u2 : u 2 = r 4 - 104#64 + BitVec.ofNat 64 (4 * i))
    (u6 : u 6 = r 4 - 200#64 + BitVec.ofNat 64 (4 * i))
    (u0 : u 0 = BitVec.ofNat 64 k) (lt : i < 8)
    (since : Changes [(r 4 - 104#64, 32)] start heap)
    (now : Adding start heap (r 4 - 104#64) (r 4 - 200#64) i k)
    (more : ∀ u g heap, Linked p CoreIndexAMD64.image heap → LateRegs M z r u →
      Changes [(r 4 - 104#64, 32)] start heap →
      number heap (r 4 - 104#64) 32 =
        (number start (r 4 - 104#64) 32 + number start (r 4 - 200#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreAMD64AddToBlockIndexBase + 614#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 584#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i k u g heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
    have code' := code .addToBlockIndex
    x_run code' 614
    have place := near_base (r 4) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551512)
      (b := 104) rfl
    have one := now.load lt
    have two : readLE start (r 4 + (18446744073709551416#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 4 - 200#64) i) := by
      rw [near_base _ _ (b := 200) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 4 - 104#64) i
    have small' := limb_lt start (r 4 - 200#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 4 - 104#64) i), ← BitVec.ofNat_add k,
      store_low] at code ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 4 - 104#64) i + limb start (r 4 - 200#64) i = y at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ _ code (by constructor <;> x_fact) (by region) (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega)).symm]
      exact ih (i := i + 1) code (by constructor <;> x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The function copies the work below the entry. An empty branch has no work. -/
private theorem below_copied (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (regs : LateRegs M z r u) (u5 : u 5 = r 4 - 200#64) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 498#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 531#64) fs fun v out =>
        Changes [(r 4 - 232#64, 32)] heap out ∧ LateRegs M z r v ∧ v 5 = r 4 - 200#64 ∧
          number out (r 4 - 232#64) 32 = coreChainWork rest.headers) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have host := site.host
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have chain := site.chain.frozen run.same
  have previous := run.previous
  have code' := run.frame.code .addToBlockIndex
  rcases rest with _ | ⟨⟨y, h⟩, rest⟩
  · rw [Branch.tip] at previous
    x_run code' 531
    x_run code' 531
    refine leads_pause (known := fun e => Changes [(r 4 - 232#64, 32)] heap e ∧
      number e (r 4 - 232#64) 32 = 0)
      ⟨by region, number_word (by decide) (by x_fact) (by x_fact) (by x_fact) (by x_fact)⟩ ?_
    clear code'
    rintro e ⟨stores, zero⟩
    exact .done ⟨rfl, rfl, stores, by constructor <;> x_fact, by x_fact, zero⟩
  · have shown : Shown (reads p) 8 (y, 152) := site.tipShown new (List.cons_ne_nil _ _)
    have some : y ≠ 0#64 := host.live (by region)
    rw [show Branch.tip ((y, h) :: rest) = y from rfl] at previous
    have work := chain.1.work
    have ⟨shown, fixed⟩ := chain.1.total.user
    x_run code' 531
    refine leads_branch (fun zero => absurd zero some) fun _ => ?_
    x_run code' 531
    refine leads_pause (known := fun e => Changes [(r 4 - 232#64, 32)] heap e ∧
      number e (r 4 - 232#64) 32 = number heap (y + 40#64) 32)
      ⟨by region, number_same (by x_fact) (by x_fact) (by x_fact) (by x_fact)⟩ ?_
    clear code'
    rintro e ⟨stores, copied⟩
    exact .done ⟨rfl, rfl, stores, by constructor <;> x_fact, by x_fact, copied.trans work⟩

set_option maxRecDepth 65536 in
/-- The function adds the work of the block and stores the sum in the entry. -/
theorem index_sum (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs M z r u)
    (u5 : u 5 = r 4 - 200#64) (proof : number heap (r 4 - 200#64) 32 = blockProof x.bits) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 498#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 686#64) fs fun v out =>
        EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs M z r v ∧ v 6 = z + 80#64 ∧
          number out (z + 80#64) 32 = coreChainWork (x :: rest.headers)) := by
  have host := site.host
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have scratch {mid fin : Memory} (changes : Changes [(r 4 - 264#64, 200)] mid fin)
      (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d mid) :
      EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d fin :=
    run.changed site changes (by simpa using by region)
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      (by simpa using ⟨by region, by region, by region, by region⟩)
  refine (below_copied site new run regs u5).bind fun ⟨_, u, g, e, _⟩
    ⟨at_, base, stores, regs, u5, below⟩ => ?_
  obtain rfl := at_
  obtain rfl := base
  dsimp only at stores regs u5 below ⊢
  have run := scratch (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE e (z + 128#64) 4 = 0#64 := by x_fact
  have proof : number e (r 4 - 200#64) 32 = blockProof x.bits := by
    rw [← proof]
    refine number_same ?_ ?_ ?_ ?_ <;> x_fact
  have regs' := regs
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs'
  have code' := run.frame.code .addToBlockIndex
  x_run code' 584
  refine leads_pause (known := fun fin => Changes [(r 4 - 104#64, 32)] e fin ∧
    number fin (r 4 - 104#64) 32 = number e (r 4 - 232#64) 32)
    ⟨by region, number_same (by x_fact) (by x_fact) (by x_fact) (by x_fact)⟩ ?_
  clear code'
  rintro e1 ⟨stores1, one⟩
  have run := scratch (stores1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE e1 (z + 128#64) 4 = 0#64 := by x_fact
  have two : number e1 (r 4 - 200#64) 32 = blockProof x.bits := by
    rw [← proof]
    refine number_same ?_ ?_ ?_ ?_ <;> x_fact
  refine sum_loop (M := M) (z := z) (start := e1) (i := 0) (k := 0) host run.frame.code stack
    (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by decide)
    (fun _ _ => rfl) .start fun v g e2 code regs since sum => ?_
  rw [one, two, below] at sum
  have run := scratch (since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE e2 (z + 128#64) 4 = 0#64 := by x_fact
  clear code stores stores1 since
  obtain ⟨v4, v3, v12, v13, v14, df⟩ := regs
  have code' := run.frame.code .addToBlockIndex
  x_run code' 686
  refine leads_pause (known := fun fin => Changes [(r 4 - 168#64, 64), (z + 80#64, 32)] e2 fin ∧
    number fin (z + 80#64) 32 = number e2 (r 4 - 104#64) 32)
    ⟨by region, number_same (by x_fact) (by x_fact) (by x_fact) (by x_fact)⟩ ?_
  clear code'
  rintro e3 ⟨stores, total⟩
  have late : ∀ s ∈ [(r 4 - 168#64, 64), (z + 80#64, 32)], ∃ q ∈ entryParts z r, Part s q :=
    List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩⟩
  have run := run.changed site stores (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  exact .done ⟨rfl, rfl, run, by x_fact, by constructor <;> x_fact, by x_fact, total.trans sum⟩

end BtcLean.Impl.ISA.X86.Chain
