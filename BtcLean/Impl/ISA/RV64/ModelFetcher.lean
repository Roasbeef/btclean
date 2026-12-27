import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.ModelCaller
import BtcLean.Impl.ISA.RV64.ModelCoins
import BtcLean.Impl.ISA.RV64.ModelObjects

/-!
  # The fetcher in the example memory on RV64

  For a witness program NewEngine asks the runtime for a table and the fetcher of its
  caller for the output that the checked input spends. The fetcher of the example is the
  record of this output, and its method returns the record.

  Checked claims:
  * The example memory holds all data that this lookup reads.
  * The runtime answers the request for the table, and the fetcher returns the record.
  * The table is the next object behind the two stacks.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.FetchPrevOut
open BtcLean.Impl.ISA.RV64.NewEngine (LookupInput GivesTables GivesOutputs ViaStacks duringLookup)
open BtcLean.Impl.ISA.RV64.Runtime (plan ret fetchBase plan_slice width)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {c : Scene} {flags : Script.Flags} {amount link sp g n q obj row : Word} {k : Nat}
  {r : Nat → Word} {m : Memory} {s start stop : State} {protect : Word → Prop}

/-- The registers of a caller that also passes the fetcher of the example. -/
abbrev fetching (c : Scene) (flags : Script.Flags) (amount link : Word) : Nat → Word :=
  passing c flags amount link Scene.purse Scene.record

private theorem table_reply (call : FetchPrevOut.TableCall permissions sp g n s)
    (used : arena.used s.mem = k) (few : k + n.toNat ≤ 7 * 2 ^ 49 - 2 ^ 23) :
    respond s = some (ret s (arena.top s.mem) 0 0 (arena.take s.mem (8 * n.toNat) fun _ => 0)) := by
  refine respond_of ?_ (fresh_spares used (by omega) _)
  have pc := call.pc
  unfold answer
  rw [ite_eq_right (by rw [pc]; decide), ite_eq_right (by rw [pc]; decide),
    ite_eq_right (by rw [pc]; decide), plan_slice (n := 8 * n.toNat) pc (by
      rw [call.type, call.size.2, show width btcdRV64TxOutPointerTypeBase = 8 by decide]),
    Option.map_some]

/-- The runtime answers the request for the table. -/
theorem table_runtime (used : arena.used start.mem = k) (few : k + n.toNat ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) :
    GivesTable permissions protect respond start (NewEngine.lookup root) g n := by
  intro s run call
  have size : (8 * n.toNat + 7) / 8 = n.toNat := by omega
  obtain ⟨top, -, keeps, storage, write, -, -⟩ :=
    fresh ((frozen_used run).trans used) (n := 8 * n.toNat) (by omega) busy fun _ => 0
  refine ⟨_, table_reply call ((frozen_used run).trans used) few, ⟨rfl, rfl, rfl, keeps⟩,
    storage, write, ?_, ?_⟩
  · change (arena.top s.mem).toNat % 8 = 0
    omega
  change DisjointRead (arena.top s.mem) (8 * n.toNat) (NewEngine.lookup root) 296
  intro j lt
  have place : (NewEngine.lookup root).toNat = 0xbffffffffffee0 := by decide
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The table is the next free object. -/
theorem table_place (via : ViaTable permissions protect respond sp g n q start stop)
    (used : arena.used start.mem = k) (few : k + n.toNat ≤ 7 * 2 ^ 49 - 2 ^ 23) :
    q = spot k ∧ arena.used stop.mem = k + n.toNat ∧ arena.Valid stop.mem := by
  obtain ⟨s, t, run, call, reply, -, at_, -, rest⟩ := via
  have size : (8 * n.toNat + 7) / 8 = n.toNat := by omega
  obtain ⟨top, after, -, -, -, -, valid⟩ := fresh ((frozen_used run).trans used)
    (n := 8 * n.toNat) (by omega) (protect := fun _ => False) (fun _ => False.elim) fun _ => 0
  obtain rfl := Option.some.inj
    (reply.symm.trans (table_reply call ((frozen_used run).trans used) few))
  refine ⟨at_.symm.trans (BitVec.eq_of_toNat_eq ?_), (frozen_used rest).trans (after.trans ?_),
    valid_frozen rest valid⟩
  · rw [spot_nat (by omega)]
    exact top
  · rw [size]

private theorem fetch_reply (pc : s.pc = fetchBase) :
    respond s = some (ret s (s.regs 10) 0 0 s.mem) := by
  refine respond_of ?_ fun _ _ => rfl
  unfold answer
  rw [ite_eq_right (by rw [pc]; decide), ite_eq_right (by rw [pc]; decide),
    ite_eq_right (by rw [pc]; decide)]
  simp (decide := true) [plan, pc]

/-- The fetcher returns its receiver. -/
theorem fetch_runtime :
    GivesOutput permissions protect respond m start sp g fetchBase obj row obj :=
  fun _ _ call => ⟨_, fetch_reply (call.pc.trans (by decide)), ⟨rfl, rfl, rfl, fun _ _ => rfl⟩,
    call.self⟩

/-- The call of the fetcher takes nothing from the heap. -/
theorem fetch_place
    (via : ViaFetch permissions protect respond m sp g fetchBase obj row q start stop)
    (used : arena.used start.mem = k) (valid : arena.Valid start.mem) :
    arena.used stop.mem = k ∧ arena.Valid stop.mem := by
  obtain ⟨s, t, run, call, reply, -, -, rest⟩ := via
  obtain rfl := Option.some.inj (reply.symm.trans (fetch_reply (call.pc.trans (by decide))))
  exact ⟨(frozen_used rest).trans ((frozen_used run).trans used),
    valid_frozen rest (show arena.Valid s.mem from valid_frozen run valid)⟩

/-- What the lookup must keep is in use after the allocation of both stacks. -/
theorem busy_lookup :
    ∀ x, duringLookup live root (spot 0) (spot 55) (spot 61) (spot 3070) x → Busy 6070 x := by
  rintro x (old | held)
  · exact busy_object (busy_object busy_objects (by decide)) (by decide) x old
  have := x.isLt
  have place : (NewEngine.lookup root).toNat = 0xbffffffffffee0 := by decide
  unfold Held at held
  rw [BitVec.toNat_sub, place] at held
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- The runtime gives the table for the lookup. -/
theorem tables_given (used : arena.used m = 0) (few : n.toNat ≤ 2 ^ 40) :
    GivesTables permissions live respond root r m n := fun vm pair main alt s via => by
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, after, -⟩ := stacks_place used via
  exact table_runtime after (by omega) busy_lookup

/-- The fetcher gives the record. -/
theorem outputs_given : GivesOutputs permissions live respond root
    (fetching c flags amount link) m n row fetchBase Scene.record :=
  fun _ _ _ _ _ _ _ _ _ => fetch_runtime

/-- The memory holds all data that the lookup reads. -/
theorem lookup_input (l : c.Fits) : LookupInput permissions live root c.start
    (fetching c flags amount link) (word c.body.inputs.val.length) 0x1000000 0x4000 fetchBase := by
  let e := entry l flags amount link (purse := Scene.purse) (object := Scene.record)
    (cache := Scene.cache)
  have w := entry_witness l (flags := flags) (amount := amount) (link := link)
    (purse := Scene.purse) (object := Scene.record) (cache := Scene.cache)
  have few := l.bounds.inputs
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have size : (word c.body.inputs.val.length).toNat = c.body.inputs.val.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have place : (Scene.purse + 24).toNat = 0xe0000010008018 := by decide
  have high : Span (Multisig.Seen permissions given) (Scene.purse + 24) 8 :=
    high_given (by omega) (by omega)
  exact {
    some := by change Scene.purse ≠ 0; decide
    type := described l (t := (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType)) (by
      delta data
      with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    count := e.size.2.2
    few := by omega
    inside := by
      change (word c.index).toNat < _
      rw [size, word, BitVec.toNat_ofNat]
      omega
    table := e.data.2.2
    entry := ⟨e.slot.1, w.slotLive, e.slot.2.1, e.slot.2.2⟩
    point := by
      have low : Low 0x4000 36 := .inl (by decide)
      exact ⟨low.held.mono fun _ => given_readable, by decide, low.live,
        low.apart (by decide) (by decide)⟩
    slot := by
      change NewEngine.Seen _ _ _ _ (Scene.purse + 24) _
      refine ⟨⟨by omega, high.mono fun _ h => h.1⟩, high.mono fun _ h => given_live h.2, ?_,
        coin_word l (k := 3) (by decide)⟩
      intro j lt
      have low : root.toNat = 0xbfffffffffff60 := by decide
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega }

end BtcLean.Impl.ISA.RV64.Model
