import BtcLean.Impl.ISA.RV64.EngineTaprootCalled

/-!
  # Spends of a Taproot output without a witness on RV64

  The caller of NewEngine passes nil for the cached hashes of a transaction
  without witness data. An input of this transaction can spend a Taproot output.
  Its witness is empty then.

  Checked claims:
  * Execute agrees with the full Script check on every such engine, for every
    pointer to the hashes. The check rejects the spend.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room space i need fee spare depth cost inner big e sum deep : Nat}
  {m : Memory} {r : Nat → Word} {old ra vm pair main alt wit x : Word}
  {sig pk key : List UInt8} {lib : Library} {flags : Script.Flags} {s : State}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- Execute agrees with the full Script check on every engine with a Taproot output key if there is
no witness. -/
theorem EngineCaller.runs_vacant
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit [] space e sum
      inner need deep big)
    (stack : need + 256 ≤ a.depth) (rich : 4 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (1, key)) (size : key.length = 32)
    (active : flags.witness = true ∧ flags.taproot = true)
    (ret : Rested false (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2)) I vm pair
      main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y)
    (enough : 10000 * fee + spare ≤ H.room s.mem) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have N := h.needs (grow := 0) (sign := 0) G ret arrival wide
  have W := A.call_needs (grow := 0) (sign := 0) (flags := flags) (pk := pk) (fee := fee)
    (need := need) ret arrival wide
  have tight := A.stack
  have shape : pk = 0x51 :: 0x20 :: key := by
    have := (later_shape found (by decide)).1
    rw [size] at this
    exact this
  have fields := ret.fields
  have read := arrival.engine.read
  have list := arrival.list.read
  have ptr : readLE s.mem (vm + 392) 8 = r 10 + 2 := fields.program 1
  have nonnil : r 10 + 2 ≠ 0 := by
    have low := (h.locking.access.lookup 0 (by rw [shape]; exact Nat.succ_pos _)).2.2.1.1
    have fits := h.locking.fits
    have long : pk.length = 34 := by rw [shape]; simp [size]
    intro nil
    have := congrArg BitVec.toNat nil
    rw [BitVec.toNat_add] at this
    change ((r 10).toNat + 2) % 2 ^ 64 = 0 at this
    omega
  have witness : tx.inputWitness i = [] := A.same
  have verdict : (scriptCheck flags coins i tx = true) = (verifyScript flags
      ⟨coins.map Coin.output, i, tx⟩ [] (0x51 :: 0x20 :: key) (tx.inputWitness i) = .ok ()) :=
    propext (scriptCheck_iff (first := []) (second := 0x51 :: 0x20 :: key) ordered selected spent
      (none' ▸ left) (shape ▸ right))
  have run := h.finish (count := 0) (price := H.charge 24) (ok := False) (space := space)
    (wit := wit) N ⟨rfl, rfl⟩ shape size active {
    freed := ⟨fun J heap extra y mem => ⟨⟨(extra y mem).1, mem.2⟩, (extra y mem).2⟩,
      guard_headless arrival⟩
    input := h.witness_slice A ret arrival wide
    found := ptr.trans_ne nonnil
    free := ⟨(congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
        fields.list.1.2.2, ⟨ret.lined.2.1, list.1⟩,
      ⟨list.1, fun k lt => ⟨list.2 k lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩,
      .inl ⟨rfl, rfl⟩, fun _ mem => absurd mem List.not_mem_nil⟩
    deep := by change 640 ≤ a.depth; omega
    answer := fun w' m' heap link cost r' sa sg more pass _ one two_ ret' st th args left' => by
      have low (off k : Nat) (fits : off + k ≤ 128) :
          readLE heap (vm + word off) k = readLE s.mem (vm + word off) k :=
        read_kept (keep := Hits (vm, 128))
          (fun x hit => one x (.inr (.inr ⟨(vm, 128), .head _, hit⟩)))
          ⟨(read.field off k (by omega)).1, fun j lt => by
            have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
            rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩
      have high (off : Nat) (fits : 384 ≤ off ∧ off + 8 ≤ 432) :
          readLE heap (vm + word off) 8 = readLE s.mem (vm + word off) 8 :=
        read_kept (keep := Hits (vm + 384, 48)) two_
          ⟨(read.field off 8 (by omega)).1, fun j lt => by
            have := hits_offset (a := vm + 384) (n := 48) (i := off - 384 + j) (by omega)
            rwa [word, BitVec.add_assoc, show (384 : Word) + BitVec.ofNat 64 (off - 384 + j) =
              BitVec.ofNat 64 off + BitVec.ofNat 64 j by
                rw [← BitVec.ofNat_add, show (384 : Word) = BitVec.ofNat 64 384 from rfl,
                  ← BitVec.ofNat_add]
                congr 1
                omega, ← BitVec.add_assoc] at this⟩
      have flagged : readLE heap vm 4 = Spend.flagWord flags := by
        have eq := low 0 4 (by decide)
        rw [show vm + word 0 = vm from BitVec.add_zero vm] at eq
        have flag := ret.flagged
        rw [h.mask] at flag
        exact eq.trans flag
      exact pass.vacant (prog := r 10 + 2) (room := space)
        (N.turns.toEndNeeds.at_ (Nat.zero_le _)) (by rw [sa]; change 680 ≤ a.depth; omega)
        (by rw [sa]; exact h.area.2) W.code
        ⟨read, ret.lined.1, (high 392 (by decide)).trans ptr, nonnil,
          (high 400 (by decide)).trans ((fields.program 2).trans (by rw [size]; rfl)),
          (high 384 (by decide)).trans (fields.program 0)⟩
        ⟨by
          change readLE heap vm 4 &&& 65536 ≠ 0
          rw [flagged]
          have on := active.2
          revert on
          generalize flags = f
          cases f
          decide +revert +kernel, (low 82 1 (by decide)).trans fields.mark⟩ left' ret'
        (by rw [sa]; exact st) (th.trans sg.symm) args
    rich := by change 3 * H.charge 24 + H.charge 24 ≤ spare; omega }
    (by rw [witness]; exact iff_false_intro verifyTaproot_nil)
    (h.called ret arrival (ra := ra) (fee := fee) (spare := spare) (k := 1)
      (by rw [none']; rfl) stack
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
      (.inr (later_bare found (by decide))) wide)
  rw [← verdict] at run
  exact run.mono fun _ done => h.judged ⟨rfl, rfl⟩ done

end BtcLean.Impl.ISA.RV64.NewEngine
