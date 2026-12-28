import BtcLean.Impl.ISA.RV64.GoSha256.BlockHead
import BtcLean.Impl.ISA.RV64.Reflect.CodePart
import BtcLean.Impl.ISA.RV64.WideGo
import BtcLean.Impl.ISA.RV64.WideLimit

/-!
  # btcd's SHA-256 block function on RV64

  The caller passes the address of the digest, the message and its length on
  the stack.

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all
    blocks of the message
  * it only writes to the chaining words and to its frame
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE)
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (chaining chaining_changes progress_all rounds slice slice_changes)
open Wide

/-- The first instructions of the block function, up to the loop. -/
def enterCode : CodeImage where
  base := 0x3fcbd0
  bytes := #[
    0x03, 0xb3, 0x0d, 0x01, 0x63, 0x66, 0x23, 0x00, 0xef, 0x52, 0x08, 0xc2, 0x6f, 0xf0, 0x5f, 0xff,
    0x23, 0x3c, 0x11, 0xfa, 0x13, 0x01, 0x81, 0xfb, 0x06, 0xe0, 0xe6, 0x6e, 0x06, 0x7f, 0x13, 0x5f,
    0x6f, 0x00, 0x1a, 0x0f, 0x33, 0x0e, 0xdf, 0x01, 0x63, 0x14, 0xde, 0x01, 0x6f, 0x30, 0xe0, 0x6e,
    0x17, 0x89, 0x65, 0x00, 0x13, 0x09, 0x09, 0x2a, 0x93, 0x09, 0x81, 0x00, 0x46, 0x6a, 0x03, 0x65,
    0x0a, 0x00, 0x83, 0x65, 0x4a, 0x00, 0x03, 0x66, 0x8a, 0x00, 0x83, 0x66, 0xca, 0x00, 0x03, 0x67,
    0x0a, 0x01, 0x83, 0x67, 0x4a, 0x01, 0x03, 0x68, 0x8a, 0x01, 0x83, 0x68, 0xca, 0x01]

/-- The last instructions of the block function. -/
def leaveCode : CodeImage where
  base := 0x4002ea
  bytes := #[
    0x82, 0x60, 0x13, 0x01, 0x81, 0x04, 0x67, 0x80, 0x00, 0x00]

variable {p : Permissions} {lib : Library} {P : Places} {m heap : Memory} {r : Nat → Word}
  {post : State → Prop} {d s : Word} {n : Nat}

/-- The first instructions are loaded. -/
theorem enter_loaded (code : blockCode.Loaded p m) : Loaded p enterCode m :=
  code.part enterCode 0 (by decide) (by rfl) (by decide) (by decide +kernel)

/-- The last instructions are loaded. -/
theorem leave_loaded (code : blockCode.Loaded p m) : Loaded p leaveCode m :=
  code.part leaveCode 0x371a (by decide) (by rfl) (by decide) (by decide +kernel)

/-- The loop and the rest of the function. -/
private theorem leads_loop (data : BlockData p m) (frame : Owned p.readable p.writable 8 P.frame)
    (state : Owned p.readable p.writable 8 (P.state, 32)) (chunk : Shown p.readable 1 P.message)
    (size : 64 * P.count < 2 ^ 64) (one : Apart P.frame (P.state, 32))
    (two : Apart P.frame P.message) (three : Apart (P.state, 32) P.message) (some : 0 < P.count)
    (start : Start P m r)
    (next : ∀ q heap, q 2 = P.low → q 27 = P.routine → BlockData p heap →
      Changes [P.frame, (P.state, 32)] m heap → chaining heap P.state =
        rounds (chaining m P.state) (slice m P.chunk (64 * P.count)) →
      Leads p lib ⟨4195050#64, q, heap⟩ post) : Leads p lib ⟨4181038#64, r, m⟩ post := by
  let part (x : Word) : Prop := ¬Outside [P.frame, (P.state, 32)] x
  have inside {u : Word × Nat} (mem : u ∈ [P.frame, (P.state, 32)])
      (own : Owned p.readable p.writable 8 u) :
      Owned (p.limit part).readable (p.limit part).writable 8 u :=
    ⟨own.toShown, own.write.1, fun i lt => ⟨own.write.2 i lt, fun out =>
      outside_iff.mp out u mem (hits_offset lt)⟩⟩
  have ready : P.Ready (p.limit part) m := {
    data := { data with
      code := ⟨data.code.mapped, data.code.executable⟩
      tableFixed := fun x hit can => data.tableFixed x hit can.1 }
    frame := inside (.head _) frame
    state := inside (.tail _ (.head _)) state
    chunk := chunk
    chunkFixed := fun x hit can => can.2 (outside_iff.mpr (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun own => two x own hit, fun own => three x own hit⟩))
    size := size
    apart := one }
  refine (loop ready some start).unlimited.bind fun v done => ?_
  obtain ⟨pc, low, routine, keep, result⟩ := done
  obtain ⟨_, q, heap⟩ := v
  subst pc
  refine next q heap low routine (data.frozen fun x no => keep x fun can => no can.1)
    (fun x out => keep x fun can => can.2 out) (result.trans ?_)
  have len : (slice m P.chunk (64 * P.count)).length / 64 = P.count := by
    simp only [Core.Sha.slice_length]
    omega
  have all := progress_all (chaining m P.state) (slice m P.chunk (64 * P.count))
  rwa [len] at all

private theorem whole_blocks (n : Nat) (small : 64 * n < 2 ^ 64) :
    BitVec.ofNat 64 (64 * n) >>> 6 <<< 6 = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The block function compresses the blocks of the message at `s` into the chaining words
at `d`. -/
theorem leads_block (data : BlockData p m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 72#64, 72))
    (args : Shown p.readable 8 (r 2 + 8#64, 24)) (guard : Shown p.readable 8 (r 27 + 16#64, 8))
    (room : Room m r 72) (first : readLE m (r 2 + 8#64) 8 = d)
    (second : readLE m (r 2 + 16#64) 8 = s)
    (third : readLE m (r 2 + 24#64) 8 = BitVec.ofNat 64 (64 * n)) (some : 0 < n)
    (small : 64 * n < 2 ^ 64) (state : Owned p.readable p.writable 8 (d, 32))
    (chunk : Shown p.readable 1 (s, 64 * n)) (one : Apart (r 2 - 72#64, 72) (d, 32))
    (two : Apart (r 2 - 72#64, 72) (s, 64 * n)) (three : Apart (d, 32) (s, 64 * n)) :
    Leads p lib ⟨4180944#64, r, m⟩ (GoReturned ⟨4180944#64, r, m⟩
      [(r 2 - 72#64, 72), (d, 32)] fun _ heap =>
        chaining heap d = rounds (chaining m d) (slice m s (64 * n))) := by
  have code := enter_loaded data.code
  rv_run code
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run code
  rw [whole_blocks n small]
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have zero : BitVec.ofNat 64 (64 * n) = 0#64 := by
      simpa using same
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
    change 64 * n = 0 at this
    omega
  rv_run code 94
  refine leads_loop (P := ⟨r 2 - 72#64, d, s, r 27, n⟩) ‹_› ?_ state chunk small ?_ ?_ three some
    ?_ fun q heap low routine data' changes result => ?_
  · dsimp only [Places.frame]
    region
  · dsimp only [Places.frame]
    region
  · dsimp only [Places.frame, Places.message]
    region
  · constructor <;> try rv_fact
    · intro j lt
      interval_cases j <;> simp only [↓readPut, Nat.reduceAdd, Nat.reduceMul, BitVec.add_zero] <;>
        exact (Changes.read (rs := [(r 2 - 72#64, 72)]) (by region) (by region)).symm
    · rfl
    · exact BitVec.add_comm _ _
  dsimp only [Places.frame, Places.message] at low routine changes result
  have code' := leave_loaded data'.code
  rv_run code'
  rv_go_return
  rw [result, slice_changes (qs := [(r 2 - 72#64, 72)]) (m := m) (by region) (by region),
    chaining_changes (qs := [(r 2 - 72#64, 72)]) (m := m) (by region) (by region)]

end BtcLean.Impl.ISA.RV64.GoSha256
