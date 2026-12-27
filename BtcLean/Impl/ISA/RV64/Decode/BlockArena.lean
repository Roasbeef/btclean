import BtcLean.Impl.ISA.RV64.Decode.BlockCount
import BtcLean.Impl.ISA.RV64.Decode.BlockLoop

/-!
  # The buffers of the loop in btcd's block reader

  Checked claims:

  * `leads_blockArena`: the function gets an empty script buffer and makes an array for the
    addresses of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p : Word}
  {cost k n : Nat} {h : BlockHeader} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- The values of a script buffer without chunks. -/
def blankArena (d : Word) (cap : Nat) (x : Word) : Arena := ⟨d, cap, [], x, 0, 0, 0⟩

set_option maxRecDepth 65536 in
/-- The function gets its buffers for `n` transactions. -/
theorem leads_blockArena (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (state : BlockState G S r m₀ cost p k m bs) (header : HeaderIn m (r 10) h)
    (count : readLE m (r 2 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n)
    (few : n ≤ 400001) (short : bs.length ≤ 4000000)
    (paid : blockBudget G 0 bs n + 2 * G.fee + 2 * (8 * n) ≤ k)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (next : ∀ q heap a d s k, q 2 = r 2 + 18446744073709551320#64 → q 27 = G.thread →
      q 7 = 0#64 → q 6 = BitVec.ofNat 64 n →
      BlockLoop G S r m₀ ⟨r 2, blockRanges r, cost, m₀⟩ [] p a d n h [] s [] n k heap bs →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 696#64, q, heap⟩
        (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out)) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 462#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  obtain ⟨now, vars, buf, apart, buffer⟩ := state
  have near := blockArena.loaded (vars.code .blockDecode)
  have near₂ := blockNext.loaded (vars.code .blockDecode)
  have ⟨code, jumps, back, cap₀, slot, back_fn, back_chan, back_buf, back_cap, back_vars, msg,
    table,
    self₀, enc⟩ := vars
  have rt := lib.rt
  have barrier := rt.flag
  have own₁ := args.spill
  have own₂ := args.msg
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockFrame blockRanges blockDepth txDepth at now
  unfold blockFrame blockRanges at apart
  go_rest 296
  go_run
  go_call lib.pools.getArena S _ _ with q₁ heap₁ ⟨type, d₀, cap, blank, new₁, new₂, apart₁⟩
  have ⟨self, array, few₀, ptr, len, room₀, size, space, off⟩ := blank
  have pointer : Within S.I (0x563dc0#64, 48) := lib.tables.transactionPointer.own
  have width : readLE S.start 0x563dc0#64 8 = 8#64 :=
    lib.tables.transactionPointer.read 0 8 8 (by decide)
  rw [show arenaType = 0x52e220#64 from rfl] at type
  go_run
  obtain ⟨x, data⟩ : ∃ x, readLE heap₁ (q₁ 11 + 24#64) 8 = x := ⟨_, rfl⟩
  go_call rt.makeSlice S _ _ 8 0 n 8 with q₂ heap₂ ⟨new₃, slots, _⟩
  go_run
  go_meet 0x2a323a [5 ↦ r 10, 6 ↦ BitVec.ofNat 64 n, 10 ↦ q₂ 10] with q₃ heap₃
  go_run 696
  refine next _ _ (q₁ 11) (q₂ 10) (blankArena d₀ cap x)
    (k - G.fee - (G.fee + 2 * (8 * n))) ?_ ?_ ?_ ?_ ⟨⟨?at_now, ?at_hold,
    List.pairwise_singleton _ _, ?at_fresh, fun _ use => use, ?at_cover,
    ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?at_release, ?_, ?_⟩,
    ⟨self, array, few₀, Nat.zero_le _, ?_, ?_, ?_, nofun, ?at_empty, ?_, ?_, ?_, ?_, ?_, ?at_alive,
      .inl ⟨rfl, rfl⟩, ⟨.nil, nofun⟩, le_rfl, le_rfl, Nat.zero_le _⟩, nofun, buf, slots, apart,
    ?_, ?_⟩, ?at_header, ?_, ?_, ?_, nofun, ?at_buffer, few, short, ?at_budget⟩
  case at_now =>
    refine (now.stores (by region)).less ?_ ?_ (fun _ mem => nomatch mem) le_rfl le_rfl <;>
      unfold blockOwn blockFrame blockRanges <;> region
  case at_hold =>
    refine Pool.stores (now.aside (hs := [(d₀, 8 * cap)]) (by region) (by region)
        (l' := blockOwn r p (q₁ 11) (q₂ 10) n) (List.forall_mem_singleton.mpr (by
        unfold blockOwn blockFrame blockRanges
        region))) now.able (by region)
  case at_fresh =>
    have made := (now.stores (m' := storeLE 8 heap₃ (r 10 + 104#64) (q₂ 10)) (by region)).made
    intro q mem
    refine made q ?_
    have order : q ∈ [(q₂ 10, 8 * n), (q₁ 11, 72), (p, 8), (d₀, 8 * cap)] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at order ⊢
    tauto
  case at_cover =>
    refine fun y use _ => outside_iff.mpr fun q mem hit => ?_
    have order : q ∈ [(d₀, 8 * cap), (q₁ 11, 72), (p, 8)] := mem
    obtain ⟨_, no, _⟩ := (now.made q (.tail _ order) y hit).2.2.2 use
    cases no
  case at_empty =>
    exact ⟨⟨Nat.mod_one _, x.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, x.isLt.le,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  case at_header => exact header.same (by region)
  case at_buffer => exact buffer.same (by region)
  case at_budget =>
    dsimp only [blankArena]
    omega
  all_goals try dsimp only [blankArena, List.length_nil]
  case at_release =>
    change _ = 2765800#64
    rv_fact
  case at_alive =>
    rv_fact
    decide
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
