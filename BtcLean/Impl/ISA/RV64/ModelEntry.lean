import BtcLean.Impl.ISA.RV64.EngineHashCaller
import BtcLean.Impl.ISA.RV64.ModelKeeper
import BtcLean.Impl.ISA.RV64.ModelProgram
import BtcLean.Impl.ISA.RV64.ModelSetup

/-!
  # The premises about NewEngine's caller in the example on RV64

  Checked claims:
  * The example meets every premise of the theorems on NewEngine and Execute for all pairs of
    scripts that parse, all transactions, all witnesses and all consensus flags that fit.
  * It also meets the premises for version-zero witness programs.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {c : Scene} {flags : Script.Flags} {ctx : SpendContext}
  {amount link purse object cache cap : Word}
  {n k depth : Nat} {r : Nat → Word} {rest : State → State → Prop} {hash : Bool}
  {g : Fin 4 → Word} {vm pair main alt : Word} {s : State}
  {m heap : Memory}

/-- The answers of the runtime between the four allocations of NewEngine and its return: none,
or the three answers for the push of a redeem script. -/
abbrev answered (c : Scene) (flags : Script.Flags) (amount link : Word) (purse : Word := 0)
    (object : Word := 0) : State → State → Prop :=
  Rest permissions respond root (passing c flags amount link purse object)

/-- NewEngine changes no input. -/
theorem given_same (kept : Preserved live root 296 m heap) (x : Word) (mem : given x) :
    heap x = m x := by
  have one : ∀ j, j < 1 → x + BitVec.ofNat 64 j = x := fun j lt => by
    obtain rfl : j = 0 := by omega
    exact BitVec.add_zero x
  have read := kept x 1 ⟨by have := x.isLt; omega, fun j lt => (one j lt).symm ▸
    given_live mem⟩ fun j lt => (one j lt).symm ▸ given_outside mem
  have read : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using read
  simpa using congrArg (BitVec.setWidth 8) read

/-- When the runtime has answered the four allocations of NewEngine with the registers `r`
and then the requests in `rest`, the four objects are at the start of the arena, and at most
`k` words are in use. -/
def Placed (c : Scene) (r : Nat → Word) (rest : State → State → Prop) (k : Nat) : Prop :=
  ∀ vm pair main alt s t, ViaStacks permissions live respond root vm pair main alt r c.start s →
    rest s t → (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      (6070 ≤ arena.used t.mem ∧ arena.used t.mem ≤ k) ∧ arena.Valid t.mem

/-- The push of a redeem script takes at most eleven words. -/
theorem answered_placed (l : c.Fits) :
    Placed c (handing cache c flags amount link purse object)
      (Rest permissions respond root (handing cache c flags amount link purse object)) 6081 :=
  fun _ _ _ _ _ _ => rest_place (start_used l)

/-- After NewEngine the heap and the stack are ready for Execute. -/
theorem built_arrival (l : c.Fits) (small : depth ≤ 2 ^ 40) (few : k ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (place : Placed c r rest k)
    (ret : Built hash g rest permissions live respond root vm pair main alt r c.start 0xc000
      (word c.sig.length) cap s) :
    Arrival permissions arena.strict (seat depth) thread given vm pair main alt s.mem ∧
      8 * (7 * 2 ^ 49 - 2 ^ 23 - k) ≤ arena.strict.room s.mem := by
  obtain ⟨_, data⟩ := ret.data
  obtain ⟨mid, before, model, via, rest, -, step, -⟩ := ret
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, used, valid⟩ := place _ _ _ _ _ _ via rest
  have run : CheckedTrace permissions before s := .single step
  have now := frozen_used run
  exact ⟨arrival_at l small (by omega) (by omega) (given_same data.kept),
    room_at (by omega) (valid_frozen run valid)⟩

/-- The arguments of NewEngine and the example memory meet every premise about its caller. The
runtime may give answers besides those for a redeem script. -/
theorem caller (l : c.Fits) (left : Spend.Parses c.sig) (right : Spend.Parses c.pk)
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (body : ctx.tx.body = c.body) (index : ctx.index = c.index)
    (witness : ctx.tx.inputWitness c.index = c.items) (small : depth ≤ 2 ^ 40)
    (few : k ≤ 7 * 2 ^ 49 - 2 ^ 23) (room : n ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - k))
    (place : Placed c (handing cache c flags amount link purse object) rest k) :
    EngineCaller permissions live given respond rest c.hashes
      signing silent arena.strict (seat depth) n c.start
      (handing cache c flags amount link purse object) root (pk := c.pk)
      (entry l flags amount link) flags ctx := by
  obtain ⟨one, two⟩ := script_low l
  obtain ⟨sig, pk⟩ := script_text l
  obtain ⟨spans, lined, sized, same, -⟩ := transaction l
  have native := native_image l.based
  have used := start_used l.based
  exact {
    top := rfl
    link := even
    guard := Low.read (a := thread + 16) (by unfold Low; decide) (by decide)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    cache := signer_allowed l
    size := rfl
    unlocking := parse_input one.aside l.sig sig left
    locking := parse_input two.aside l.pk pk right
    short := ⟨l.sig, l.pk⟩
    source :=
      have low : Low 0x2000 64 := .inl (by decide)
      ⟨low.held.mono fun _ => given_readable, (by decide : (0x2000 : Word).toNat % 8 = 0), low.live,
        low.apart (by decide) (by decide)⟩
    witness := fun on => ⟨paired on, by rw [witness]; exact entry_witness l, native.1⟩
    wrapped := fun _ _ => ⟨redeem_stack l, final_image l⟩
    setup := engine_setup l
    parser := parser_image l
    scanner := push_image l
    stack := stack_setup l
    free := stack_clear
    objects := objects used
    engine := fun vm t via => by
      obtain rfl := engine_place used via
      exact object_clear (by decide) (by decide)
    array := fun vm pair t via => by
      obtain ⟨rfl, rfl, -⟩ := pair_place used via
      exact object_clear (by decide) (by decide)
    allocations := allocations used
    inputs := fun x mem => ⟨given_live mem, given_outside mem⟩
    image := loop_image l
    checks := signature_image l
    scripts := ⟨one.held, two.held⟩
    spans := Legacy.spans_mono (fun _ h => ⟨given_readable h, h⟩) spans
    lined := lined
    sized := sized
    body := ⟨body.trans same.symm, index⟩
    area := ⟨(by decide : old = root + 160), (by decide : 48 ≤ 136)⟩
    later := fun _ _ _ _ _ _ _ ret => by
      obtain ⟨arrival, enough⟩ := built_arrival l small few place ret
      exact ⟨arrival, room.trans enough⟩ }

/-- The caller passes the hashes of the transaction. -/
theorem hash_caller (l : c.Fits) (body : ctx.tx.body = c.body) {sig pk : List UInt8}
    {amount : Word} :
    HashCaller permissions given c.start (passing c flags amount link purse object) flags sig pk
      ctx.tx.body where
  present _ _ _ := by
    change Scene.cache ≠ 0
    decide
  hashes _ _ := body ▸ cached_hashes l

/-- The witness, the amount and the hash calls also meet the premises for a version-zero
witness program. -/
theorem program_caller (l : c.Fits)
    (witness : ctx.tx.inputWitness c.index = c.items) :
    ProgramCaller permissions (library arena) arena.strict signing silent given c.start
      (handing cache c flags ctx.amount.toBitVec link purse object) ctx c.index Scene.table
      (c.things c.items.length) c.items.length 0x1000 32 inner 0x2000 0x1000 24000 where
  amount := rfl
  hasher := hash_tools l
  serves := (witness_services l).now (fun _ mem => ⟨given_readable mem, mem⟩) fun _ _ => rfl
  cached m room := GoBump.strict_cached usable.1 (by
    have : 0 < SegwitHash.cost arena.strict 32 := by decide
    exact this.trans_le room)
  price := by decide
  verify := linked l (by
    delta code
    with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  pay := pay_tools l
  ready m room := GoBump.strict_cached usable.1 (by
    have : 0 < WitnessKeyHash.payCost arena.strict := by decide
    exact this.trans_le room)
  stack := by decide
  copy n le := by
    rw [charge_eq]
    omega
  slice := by
    rw [things_length]
    change NewEngine.SliceAt c.start (Spend.TxRead.entry c.start (0x2000 + 8) c.index + 64) _ _ _
    rw [(transaction l).2.2.2.2.2]
    exact slice_at l
  witness := witnessed l
  few := by
    rw [things_length]
    exact Nat.lt_of_le_of_lt l.items (by decide)
  same := witness.trans things_bytes.symm

end BtcLean.Impl.ISA.RV64.Model
