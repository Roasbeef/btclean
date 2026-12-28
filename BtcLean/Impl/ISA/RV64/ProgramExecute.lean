import BtcLean.Impl.ISA.Spend.ScriptAnswer
import BtcLean.Impl.ISA.RV64.ProgramSign
import BtcLean.Impl.ISA.RV64.ProgramStart
import BtcLean.Impl.ISA.RV64.ScriptHashKeyHashReach

/-!
  # Execute on a P2WPKH spend on RV64

  Checked claims:
  * From the first opcode of a key hash script that comes from a witness
    program, every run returns to the caller with the key-hash answer.
  * From the entry of Execute, every run returns to the caller. The error is nil
    if and only if the key-hash answer of the rule for the witness is true.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Services checkArea firstRun keyHashReach payload)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap prog room wit wcap txs sigPtr keyPtr : Word}
  {digest sig key : List UInt8} {op : UInt8} {flags : Script.Flags} {ctx : SpendContext} {t : State}
  {depth e fee e' fee' k v items sigCap keyCap : Nat}

/-- What a key hash script takes from the heap at most. -/
def pairCost (H : GoHeap) (V E : Service) (hash fee : Nat) : Nat :=
  H.charge 20 + hash + (H.charge 1 + H.charge 21 + H.charge 24) + signCost H V E fee

/-- From the first opcode of a key hash script, every run returns to the
caller of Execute. The script comes from a witness program, and the two items
of the witness are on the stack. -/
theorem keyHashFinish {J : Word → Prop} {heap : Memory} {arr o room' : Word} {hash : List UInt8}
    {spent : Nat} {u2 : State} (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v op items digest flags ctx)
    (done : ProgramEntered p H I J m heap old g vm arr main ra o room' wit
      (Script.payToPubKeyHashScript hash) 2 depth spent u2)
    (width : hash.length = 20) (cached2 : writerAssert.Cached p H u2.mem)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63)
    (even : ra &&& ~~~1 = ra) (space : pairCost H V E fee fee' ≤ H.room heap)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔
        Spend.keyHashAnswer flags ctx .witnessV0 hash sig key = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post u2 := by
  have steady := h.serves.steady
  have deep := h.deep
  unfold pairCost at space
  have wide := done.wide
  have frame2 := done.frame
  have same := frame2.same
  have field2 (off n : Nat) (fits : off + n ≤ 104 ∨ 384 ≤ off ∧ off + n ≤ 440) :
      readLE heap (vm + word off) n = readLE m (vm + word off) n := done.field off n fits
  have head (j : Nat) (hj : j < 2) {x y z : Word}
      (s : NewEngine.SliceAt m (wit + word (24 * j)) x y z) :
      NewEngine.SliceAt heap (main + word (24 * j)) x y z := by
    have r (x : Word) (mem : x ∈ [(0 : Word), 8, 16]) :
        readLE heap (main + word (24 * j) + x) 8 = readLE m (wit + word (24 * j) + x) 8 :=
      done.placed j hj x mem
    exact ⟨(r 0 (by simp)).trans s.1, (r 8 (by simp)).trans s.2.1,
      (r 16 (by simp)).trans s.2.2⟩
  have text (b : Word) (l : List UInt8) (read : Span I b l.length ∧ Span p.readable b l.length ∧
      ∀ i (hi : i < l.length), m (b + word i) = l[i].toBitVec) :
      Span J b l.length ∧ Span p.readable b l.length ∧
        ∀ i (hi : i < l.length), heap (b + word i) = l[i].toBitVec :=
    ⟨read.1.mono wide, read.2.1, fun i hi => (same _ (read.1.2 i hi)).trans (read.2.2 i hi)⟩
  -- The first four opcodes of the key hash script.
  refine (steady.served (keyHashReach (d := 0) (rest := signCost H V E fee') (sig := sig)
    (key := key) (sigPtr := sigPtr) (keyPtr := keyPtr) (sigCap := sigCap) (keyCap := keyCap)
    services concats ⟨by omega, h.deep.2.1, h.deep.2.2.1⟩ h.aligned h.apart done.entered
    (h.handlers.after frame2 wide) (h.verify.after frame2 wide)
    ⟨h.dup.1, h.dup.2.1.mono wide, h.dup.now frame2⟩ done.parsed rfl width (by decide)
    (head 0 (by decide) (by simpa [word] using sigItem)) (head 1 (by decide) keyItem)
    (text _ _ keyRead) caps.2 sizes.2 (by omega) even) cached2).bind ?_
  rintro u3 ⟨⟨right, J', heap', ordinal, opcount, now⟩ | ⟨wrong, pc3, sp3, g3, tag, kept⟩, cached3⟩
  · have total := Spend.keyHashLength width
    refine witnessSignRun (slices := ⟨keyPtr, keyCap, sigPtr, sigCap⟩) (flags := flags)
      services.boxes services.calls.digest services.calls.parses services.calls.target
      services.calls.classifies
      (h.serves.now (fun x mem => ⟨mem.1, wide x mem.2⟩) fun x mem => same x mem.2) cached3 ?_
      ((congrArg UInt64.ofBitVec (field2 416 8 (by decide))).trans h.amount) now h.deep.1 h.aligned
      h.apart (h.tools.after frame2 wide) total ?_ (h.images.later frame2 wide) h.depths
      (h.inputs.later same wide field2) ((field2 82 1 (by decide)).trans h.unmarked)
      (by rw [field2 0 4 (by decide)]; exact h.clean) (text _ _ keyRead) (text _ _ sigRead) sizes
      caps even fun v pc sp g' iff_ kept => next v pc sp g' ?_ fun x mem =>
        (kept x (wide x mem)).trans (same x mem)
    · rw [field2 96 8 (by decide)]
      exact h.hashes.now (fun x mem => ⟨mem.1, wide x mem.2⟩) fun x mem => same x mem.2
    · simp [Spend.keyHashEncoding width, width]
    · rw [iff_, Spend.keyHashAnswer, ite_eq_left right]
  · refine next u3 pc3 sp3 g3 ?_ fun x mem => (kept x (wide x mem)).trans (same x mem)
    rw [Spend.keyHashAnswer, ite_eq_right wrong]
    exact iff_of_false (by simpa using tag) nofun

/-- What the spend takes from the heap at most. -/
def programCost (H : GoHeap) (V E : Service) (hash fee : Nat) : Nat :=
  H.charge 24 + verifyCost H + pairCost H V E hash fee

/-- Execute on a P2WPKH input with two witness items of at most 520 bytes. -/
theorem executeProgramRun (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v 0x14 2 digest flags ctx)
    (yes : Script.castToBool digest = true)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63)
    (even : ra &&& ~~~1 = ra) (space : programCost H V E fee fee' ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔
        Spend.keyHashAnswer flags ctx .witnessV0 digest sig key = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  unfold programCost at space
  refine (programEntered services h yes sigItem keyItem sizes (by omega) pc link top thread ptr
    mem).bind ?_
  rintro u2 ⟨⟨J, heap, arr, o, done⟩, cached2⟩
  exact keyHashFinish services concats h done h.hash cached2 sigItem keyItem sigRead keyRead sizes
    caps even (by have := done.grown.room; omega) next

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
