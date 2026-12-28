import BtcLean.Impl.ISA.RV64.GoSha256.WriteStage

/-!
  # The full blocks in the Write method of btcd's SHA-256 digest on RV64

  The method gives at most 64 KiB to one call of the block function.

  Checked claims:
  * `leads_chunks`: from the head of the loop over the calls, the function adds
    all bytes and returns
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  chaining_changes)
open BtcLean.Impl.ISA.GoDigest (Held)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {n c k b : Nat} {msg : List UInt8}

/-- 64 KiB less. -/
theorem lower {a w : Nat} (hw : w = 65536) (le : w ≤ a) :
    BitVec.ofNat 64 a + 18446744073709486080#64 = BitVec.ofNat 64 (a - w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536

/-- The last call of the block function and the rest of the bytes. -/
private theorem last_call (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u5 : u 5 = BitVec.ofNat 64 (64 * b)) (u10 : u 10 = r 10)
    (u11 : u 11 = r 11 + BitVec.ofNat 64 k) (u12 : u 12 = BitVec.ofNat 64 (n - k))
    (u13 : u 13 = BitVec.ofNat 64 (c - k)) (whole : (msg.length + k) % 64 = 0) (some : 0 < b)
    (le : k + 64 * b ≤ n) (few : n < k + 64 * b + 64) (small : 64 * b ≤ 65536) :
    Leads p lib ⟨4179122#64, u, heap⟩ (Wrote m r n msg) := by
  have fin {k u heap} := keeping (k := k) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  rv_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at h
    omega
  have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, 64 * b) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have block := prog.block
  rv_run code
  rv_go_call leads_block (n := b) (d := r 10) (s := r 11 + BitVec.ofNat 64 k) (data := block)
    (some := some) with q heap' moved state
  rv_run code
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run code 240
  simp only [count_mask (show 64 * b < 2 ^ 63 by omega) (show c - k < 2 ^ 63 by omega)]
  have full : Held heap' (r 10) (msg ++ slice m (r 11) (k + 64 * b)) := by
    rw [slice_add, ← List.append_assoc]
    have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
      rw [List.length_append, slice_length]
      exact whole
    refine held.full ?_ (state.trans ?_)
    · rw [List.length_append, slice_length, slice_length]
      omega
    · rw [len, chaining_changes (m := heap) (qs := [(r 2 - 160#64, 160)]) (by region) (by region),
        slice_changes (m := m) (qs := writes r) (by region) (by region)]
      rfl
  refine fin (k := k + 64 * b) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, full, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ le
    ?_ ?_
  all_goals try rv_fact
  · congr 1
    omega
  · intro more
    rw [ite_eq_left (by omega), BitVec.and_allOnes, BitVec.ofNat_add]
  · exact count_sub (by omega)
  · omega
  · omega

/-- A call of the block function with 64 KiB. -/
private theorem step (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u5 : u 5 = BitVec.ofNat 64 (64 * b)) (u10 : u 10 = r 10)
    (u11 : u 11 = r 11 + BitVec.ofNat 64 k) (u12 : u 12 = BitVec.ofNat 64 (n - k))
    (u13 : u 13 = BitVec.ofNat 64 (c - k)) (whole : (msg.length + k) % 64 = 0)
    (le : k + 64 * b ≤ n) {w : Nat}
    (hw : w = 65536) (large : 65536 < 64 * b)
    (next : ∀ v out, WriteStage p m r n msg (k + w) v out →
      v 5 = BitVec.ofNat 64 (64 * (b - 1024)) → v 10 = r 10 →
      v 11 = r 11 + BitVec.ofNat 64 (k + w) → v 12 = BitVec.ofNat 64 (n - (k + w)) →
      v 13 = BitVec.ofNat 64 (c - (k + w)) →
      Leads p lib ⟨4179122#64, v, out⟩ (Wrote m r n msg)) :
    Leads p lib ⟨4179122#64, u, heap⟩ (Wrote m r n msg) := by
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  rv_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · rw [toNat_small (by omega)] at h
    omega
  have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, 64 * 1024) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have block := prog.block
  rv_run code
  rv_go_call leads_block (n := 1024) (d := r 10) (s := r 11 + BitVec.ofNat 64 k) (data := block)
    with q heap' moved state
  rv_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun h => absurd h (by omega)
  rv_run code 338
  have ahead : (0#64 - BitVec.ofNat 64 (c - k - w)).sshiftRight 63 = BitVec.allOnes 64 :=
    (count_mask (a := 0) (by decide) (by omega)).trans (ite_eq_left (by omega))
  rw [lower hw (by omega), lower hw (by omega), lower hw (by omega), ahead, BitVec.allOnes_and,
    show 65536#64 = BitVec.ofNat 64 w by rw [hw]]
  have full : Held heap' (r 10) (msg ++ slice m (r 11) (k + w)) := by
    rw [show 64 * 1024 = w by omega] at state
    rw [slice_add, ← List.append_assoc]
    have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
      rw [List.length_append, slice_length]
      exact whole
    refine held.full ?_ (state.trans ?_)
    · rw [List.length_append, slice_length, slice_length]
      omega
    · rw [len, chaining_changes (m := heap) (qs := [(r 2 - 160#64, 160)]) (by region) (by region),
        slice_changes (m := m) (qs := writes r) (by region) (by region)]
      rfl
  refine next _ _ ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, full, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
  all_goals try rv_fact
  · congr 1
    omega
  · congr 1
    omega
  · rw [BitVec.ofNat_add]
  · rw [Nat.sub_sub]
  · rw [Nat.sub_sub]

/-- The loop over the calls of the block function. It starts with `b` full blocks and less than
one more block. -/
theorem leads_chunks (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) : ∀ b k u heap, WriteStage p m r n msg k u heap →
      u 5 = BitVec.ofNat 64 (64 * b) → u 10 = r 10 → u 11 = r 11 + BitVec.ofNat 64 k →
      u 12 = BitVec.ofNat 64 (n - k) → u 13 = BitVec.ofNat 64 (c - k) →
      (msg.length + k) % 64 = 0 → 0 < b → k + 64 * b ≤ n → n < k + 64 * b + 64 →
      Leads p lib ⟨4179122#64, u, heap⟩ (Wrote m r n msg) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro k u heap stage u5 u10 u11 u12 u13 whole some le few
    by_cases small : 64 * b ≤ 65536
    · exact last_call keep call stage u5 u10 u11 u12 u13 whole some le few small
    · refine step keep call stage u5 u10 u11 u12 u13 whole le rfl
        (by omega) fun v out next v5 v10 v11 v12 v13 => ?_
      exact ih (b - 1024) (by omega) _ v out next v5 v10 v11 v12 v13 (by omega) (by omega)
        (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.GoSha256
