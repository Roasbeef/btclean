import BtcLean.Impl.ISA.RV64.Chain.GetBlockProof
import BtcLean.Impl.ISA.RV64.Chain.IndexTotal
import BtcLean.Impl.ISA.Symbolic.Sum

/-!
  # The work of the new entry in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_sum`: the function writes the work of the branch with the new entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus.Pow (blockProof coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The loop that adds the work of the block to the work below. -/
private theorem sum_loop {start : Memory} {post : State → Prop} {i k : Nat}
    (host : Host p lib cell start) (code : Linked p CoreIndexRV64.image heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 5088#64, 5088))
    (regs : LateRegs cell M z r u) (u16 : u 16 = r 2 - 136#64) (u10 : u 10 = r 2 - 104#64)
    (u14 : u 14 = r 2 - 136#64 + BitVec.ofNat 64 (4 * i))
    (u11 : u 11 = r 2 - 232#64 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = BitVec.ofNat 64 k) (lt : i < 8)
    (since : Changes [(r 2 - 136#64, 32)] start heap)
    (now : Adding start heap (r 2 - 136#64) (r 2 - 232#64) i k)
    (more : ∀ u heap, Linked p CoreIndexRV64.image heap → LateRegs cell M z r u →
      u 16 = r 2 - 136#64 → Changes [(r 2 - 136#64, 32)] start heap →
      number heap (r 2 - 136#64) 32 =
        (number start (r 2 - 136#64) 32 + number start (r 2 - 232#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreRV64AddToBlockIndexBase + 508#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 482#64, u, heap⟩ post := by
  have keep := host.keep
  induction h : 8 - i generalizing i k u heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
    have code' := code .addToBlockIndex
    rv_run code'
    have place := near_base (r 2) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551480) (b := 136)
      rfl
    have one := now.load lt
    have two : readLE start (r 2 + (18446744073709551384#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 2 - 232#64) i) := by
      rw [near_base _ _ (b := 232) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 2 - 136#64) i
    have small' := limb_lt start (r 2 - 232#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 2 - 136#64) i), ← BitVec.ofNat_add k]
      at code ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 2 - 136#64) i + limb start (r 2 - 232#64) i = y at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ code (by constructor <;> rv_fact) (by rv_fact) (by region)
        (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega))]
      exact ih (i := i + 1) code (by constructor <;> rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The function adds the work of the block and stores the sum in the entry. -/
theorem index_sum (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (run : EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs cell M z r u)
    (u9 : u 9 = r 2 - 264#64)
    (below : number heap (r 2 - 264#64) 32 = coreChainWork rest.headers) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 432#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 554#64) fun v out =>
        EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs cell M z r v ∧ v 10 = z + 80#64 ∧
          number out (z + 80#64) 32 = coreChainWork (x :: rest.headers)) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, header, uint, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have keep := host.keep
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have bits : readLE heap (z + 40#64 + 132#64) 4 = x.bits.toBitVec.setWidth 64 := by
    rw [BitVec.add_assoc]
    exact run.fields.bits
  have code' := code .addToBlockIndex
  rv_run code'
  rv_call (leads_getBlockProof (bits := x.bits)) host header uint with q out changes result
  obtain ⟨_, proof⟩ := result
  rw [← sub_literal _ (b := 232) (c := 18446744073709551384) rfl] at proof changes
  have late : ∀ s ∈ [(r 2 - 232#64, 32), (r 2 - 320#64 - 4768#64, 4768)],
      ∃ q ∈ entryParts z r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
  have run := run.changed site changes (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  have low : number out (r 2 - 264#64) 32 = coreChainWork rest.headers := by
    rw [← below]
    refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
  have code' := code .addToBlockIndex
  rv_run code' 482
  refine leads_pause (known := fun e => Changes [(r 2 - 136#64, 32)] out e ∧
    Host p lib cell e ∧ Linked p CoreIndexRV64.image e ∧
    number e (r 2 - 136#64) 32 = coreChainWork rest.headers ∧
    number e (r 2 - 232#64) 32 = blockProof x.bits)
    ⟨by region, by assumption, by assumption, ?_, ?_⟩ ?_
  · rw [← low]
    refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
  · rw [← proof]
    refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
  rintro e ⟨stores, host, code, one, two⟩
  have scratch {mid fin : Memory} (changes : Changes [(r 2 - 312#64, 208)] mid fin)
      (run : EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d mid) :
      EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d fin :=
    run.changed site changes (by simpa using by region)
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      (by simpa using ⟨by region, by region, by region, by region⟩)
  have run := scratch (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE e (z + 128#64) 4 = 0#64 := by rv_fact
  refine sum_loop (cell := cell) (M := M) (z := z) host code stack
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
    (by rv_fact)
    (by rv_fact) (i := 0) (k := 0) (by rv_fact) (by rv_fact)
    (by rv_fact) (by decide) (fun _ _ => rfl) .start fun v heap2 code regs v16 since sum => ?_
  rw [one, two] at sum
  have run := scratch (since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE heap2 (z + 128#64) 4 = 0#64 := by rv_fact
  obtain ⟨v2, v18, v19, v20, v21, v22, kept'⟩ := regs
  have code' := code .addToBlockIndex
  have ⟨host, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  rv_run code'
  refine leads_pause (known := fun e => Changes [(r 2 - 200#64, 64)] heap2 e ∧ Host p lib cell e ∧
    number e (r 2 - 168#64) 32 = (coreChainWork rest.headers + blockProof x.bits) % 2 ^ 256)
    ⟨by region, by assumption, ?_⟩ ?_
  · rw [← sum]
    refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
  rintro e2 ⟨stores2, host, total⟩
  have run := scratch (stores2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)) run
  have status : readLE e2 (z + 128#64) 4 = 0#64 := by rv_fact
  rv_call (leads_copy (n := 32) (al := 8) (be := 8) host.bytes) with q2 out2 changes2 copied
  obtain ⟨back, copied⟩ := copied
  have late : ∀ s ∈ [(z + 80#64, 32), (r 2 - 320#64 - 4096#64, 4096)],
      ∃ q ∈ entryParts z r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _),
    by region⟩, List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
  have run := run.changed site changes2 (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  refine reached ⟨run, by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, by rv_fact, (number_same (m := e2) (a := r 2 - 168#64) ?_ ?_ ?_
      ?_).trans total⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
