import BtcLean.Impl.ISA.InSlice
import BtcLean.Impl.ISA.Spend.SerializerOutputs
import BtcLean.Impl.ISA.TaprootMessage
import BtcLean.Impl.ISA.X86.AmountRuns
import BtcLean.Impl.ISA.X86.BufferRuns
import BtcLean.Impl.ISA.X86.OutPointRun
import BtcLean.Impl.ISA.X86.TxOutRun
import BtcLean.Impl.ISA.X86.VarBytesRun
import BtcLean.Impl.ISA.X86.WireTag

/-!
  # The linked writers for a buffer on x86-64

  WriteVarBytes, WriteTxOut, WriteOutPoint and binary.Write run as machine code.
  Only the pool of buffers and the allocator belong to the library. The fact about
  the Write method of the buffer is a premise, which its linked code gives.

  Checked claims:
  * The linked code gives the facts that the Taproot code needs.
  * The linked binary.Write also appends an int64 to a buffer.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Integer Sink)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d most fee cost : Nat}
  {I K : Word → Prop} {first m : Memory}

/-- The code is loaded, and the library serves the calls with `d` bytes of
stack. -/
structure BufferLoans (p : Permissions) (lib : Library) (H : GoHeap) (d most fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop extends Loans p lib H d I start where
  /-- The code of the writers and of their deferred functions. -/
  writers : ∀ t ∈ writerTexts, Linked p I start t
  /-- The code of WriteOutPoint. -/
  point : Linked p I start (btcdAMD64WriteOutPointBase, btcdAMD64WriteOutPoint)
  /-- The code of its deferred function. -/
  last : Linked p I start (btcdAMD64WriteOutPointDeferBase, btcdAMD64WriteOutPointDefer)
  /-- The code and the constants of binary.Write. -/
  tags : Tags p I start
  /-- The constants of binary.Write for an int32. -/
  signed : Integer.Loaded .int32 p I start
  /-- The code of the Write method. -/
  method : Linked p I start (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite)
  /-- The method table of the buffer. -/
  table : Constant p I start (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
  /-- Every run of the Write method appends its input. -/
  calls : WriteRuns p lib H d most fee I start

private theorem linked_more {t : Word × Array (BitVec 8)} (h : Linked p K first t)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = first x) : Linked p I m t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

private theorem constant_more {t : Word × Array (BitVec 8)} (h : Constant p K first t)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = first x) : Constant p I m t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The code and the services for a caller with more inputs. -/
theorem BufferLoans.widen (h : BufferLoans p lib H d most fee K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : BufferLoans p lib H d most fee I m where
  codes := ⟨h.codes.1, fun t mem => linked_more (h.codes.2 t mem) sub same⟩
  outer t mem := linked_more (h.outer t mem) sub same
  pool := h.pool
  slices := h.slices
  byte := constant_more h.byte sub same
  cell := h.cell.mono fun x mem => ⟨mem.1, sub x mem.2⟩
  writers t mem := linked_more (h.writers t mem) sub same
  point := linked_more h.point sub same
  last := linked_more h.last sub same
  tags := ⟨h.tags.user, fun t mem => linked_more (h.tags.code t mem) sub same,
    fun t mem => constant_more (h.tags.data t mem) sub same⟩
  signed := ⟨linked_more h.signed.1 sub same, constant_more h.signed.2.1 sub same,
    constant_more h.signed.2.2.1 sub same, constant_more h.signed.2.2.2 sub same⟩
  method := linked_more h.method sub same
  table := constant_more h.table sub same
  calls := h.calls.widen sub same

/-- A caller may count the ranges that a call reads among the inputs. -/
private theorem reads {J : Word → Prop} {start : Memory} {o ptr cap base : Word}
    {msg : List UInt8} {top : Nat} {code : Array (BitVec 8)} {s : State}
    (needs : BufferLoans p lib H d most fee K first)
    (enter : GoEnter p H depth top base code I start s) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → start x = first x)
    (own : HeldBuffer p H ⟨s.regs 4, depth, top⟩ I o ptr cap msg s.mem)
    (off : ∀ x, J x → (⟨s.regs 4, depth, top⟩ : StackArea).Off x)
    (safe : ∀ x, J x → H.Safe (s.regs 4) s.mem x)
    (clear : ∀ x, J x → ∀ r ∈ [(o, 40), (ptr, cap.toNat)], r.2 ≤ (x - r.1).toNat) :
    GoEnter p H depth top base code (fun x => I x ∨ J x) s.mem s ∧
      BufferLoans p lib H d most fee (fun x => I x ∨ J x) s.mem ∧
      HeldBuffer p H ⟨s.regs 4, depth, top⟩ (fun x => I x ∨ J x) o ptr cap msg s.mem :=
  ⟨{ enter with frame := enter.frame.rebase.protect off safe },
    needs.widen (fun x mem => .inl (sub x mem))
      fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem),
    { own with
      head := { own.head with
        apart := fun x mem => mem.elim (own.head.apart x) fun mem => clear x mem _ (.head _) }
      data := { own.data with
        apart := fun x mem => mem.elim (own.data.apart x) fun mem =>
          clear x mem _ (.tail _ (.head _)) } }⟩

/-- Every run of binary.Write with one of the integers appends its bytes to the
buffer. -/
theorem BufferLoans.integer {n : Integer} {ptr cap : Word} {msg : List UInt8} {s : State}
    (needs : BufferLoans p lib H d most fee I m) (tables : Integer.Loaded n p I m)
    (enter : GoEnter p H depth 56 btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite I m s)
    (tab : s.regs 0 = btcdAMD64WriterITabBase)
    (own : HeldBuffer p H ⟨s.regs 4, depth, 56⟩ I (s.regs 3) ptr cap msg s.mem)
    (order : s.regs 1 = btcdAMD64LittleEndianITabBase) (zero : s.regs 7 = btcdAMD64ZeroBase)
    (type : s.regs 6 = (Integer.type n).1) (short : msg.length + n.width ≤ most)
    (money : cost ≤ H.room s.mem)
    (source : Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 8) n.width) (floor : 432 ≤ depth)
    (deep : 216 + d ≤ depth) (small : H.charge n.width + fee ≤ cost) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 8) (word n.width))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        cost s.mem t.mem) s := by
  have base' := own.holds.base
  have cap' := own.holds.room
  refine (tag_run (kind := .buffer fee most) (ptr := s.regs 8) enter needs.toLoans needs.tags tables
    ⟨needs.method, needs.table, needs.calls⟩ ⟨floor, deep⟩ ⟨tab, ⟨ptr, cap, own⟩, nofun, nofun⟩
    ⟨rfl, rfl, order, zero, type, rfl⟩ source rfl short (small.trans money)).mono
    fun t ⟨back, ok, took, effect⟩ => ⟨back, ok, ?_, ?_⟩
  · change Appends p H _ (readLE s.mem (s.regs 3) 8)
      (readLE s.mem (s.regs 3 + 16) 8) _ _ _ at took
    rwa [base', cap', ← n.argument] at took
  change GoEffect p _ H _ [(s.regs 3, 40), (readLE s.mem (s.regs 3) 8,
    (readLE s.mem (s.regs 3 + 16) 8).toNat), (s.regs 4 + 8, 48)] _ _ _ at effect
  rw [base', cap'] at effect
  exact effect.weaken small

/-- The linked code gives the facts that its callers need. -/
theorem BufferLoans.runs (needs : BufferLoans p lib H d most fee K first)
    (deep : 376 + d ≤ depth) (floor : 432 ≤ depth) (price : H.charge 8 + 4 * fee ≤ cost)
    (small : H.charge 4 + fee ≤ cost) (few : most < 2 ^ 63) :
    BufferRuns p lib H depth most cost K first where
  script I start ptr cap msg input s sub same enter tab _ own short _ size room
      source clear bytes money := by
    obtain ⟨enter, more, sink⟩ := reads (J := InSlice (s.regs 7) input.length) needs enter sub same
      own (fun x mem => InSlice.all source.2.2 mem) (fun x mem => InSlice.all source.2.1 mem)
      fun x mem r one => InSlice.clear (fun q mem' => clear q (by
        obtain rfl := List.mem_singleton.mp mem'
        exact one)) mem
    have base' := own.holds.base
    have cap' := own.holds.room
    have small : input.length < 2 ^ 63 := by
      rw [Script.Sighash.serializeScriptCode, List.length_append] at short
      omega
    refine (VarBytes.varBytes_run
      (a := ⟨s.regs 0, s.regs 3, s.regs 7, input.length, s.regs 8, .buffer fee most⟩)
      enter more.toLoans more.writers ⟨more.method, more.table, more.calls⟩ (by omega)
      ⟨tab, ⟨ptr, cap, sink⟩, nofun, nofun⟩ ⟨rfl, rfl, rfl, size, rfl⟩ rfl room
      source.1 ((InSlice.span source.1).mono fun _ => .inr) (size ▸ bytes) ?_ small
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t ⟨back, ok, took, effect⟩ => ⟨back, ok, ?_, ?_⟩
    · change _ ≤ most
      rw [List.append_assoc, List.length_append]
      exact short
    · change Appends p H _ (readLE s.mem (s.regs 3) 8)
        (readLE s.mem (s.regs 3 + 16) 8) _ _ _ at took
      rwa [base', cap', List.append_assoc] at took
    · change GoEffect p _ H _ [(s.regs 3, 40), (readLE s.mem (s.regs 3) 8,
        (readLE s.mem (s.regs 3 + 16) 8).toNat), (s.regs 4 + 8, 48)] _ _ _ at effect
      rw [base', cap'] at effect
      exact effect.weaken (Nat.le_trans (by dsimp only [Sink.fee]; omega) price)
  output I start ptr cap msg s sub same enter tab _ own _ _ short money _
      record clear script apart full := by
    obtain ⟨enter, more, sink⟩ := reads (J := fun x => InSlice (s.regs 6) 32 x ∨
        InSlice (readLE s.mem (s.regs 6 + 8) 8) (TxRead.count s.mem (s.regs 6 + 8)) x)
      needs enter sub same own
      (fun x mem => mem.elim (InSlice.all record.2.2) (InSlice.all script.2.2))
      (fun x mem => mem.elim (InSlice.all record.2.1) (InSlice.all script.2.1))
      fun x mem r one => mem.elim
        (InSlice.clear fun q mem' => clear q (by
          obtain rfl := List.mem_singleton.mp mem'
          exact one))
        (InSlice.clear fun q mem' => apart q (by
          obtain rfl := List.mem_singleton.mp mem'
          exact one))
    have base' := own.holds.base
    have cap' := own.holds.room
    have small : TxRead.count s.mem (s.regs 6 + 8) < 2 ^ 63 := by
      have length : (TxRead.slice s.mem (s.regs 6 + 8)).length =
          TxRead.count s.mem (s.regs 6 + 8) := List.length_ofFn
      rw [SerializerOutputs.fields, List.length_append] at short
      change _ + (_ + (TxRead.slice s.mem (s.regs 6 + 8)).length) ≤ _ at short
      omega
    refine (txOut_run (kind := .buffer fee most) (row := s.regs 6)
      enter more.toLoans more.writers ⟨more.method, more.table, more.calls⟩ deep
      ⟨tab, ⟨ptr, cap, sink⟩, nofun, nofun⟩ ⟨rfl, rfl, rfl⟩
      ⟨record.1.1, fun i hi => ⟨record.1.2 i hi, .inr (.inl ⟨i, hi, rfl⟩)⟩⟩
      ⟨script.1.1, fun i hi => ⟨script.1.2 i hi, .inr (.inr ⟨i, hi, rfl⟩)⟩⟩ full ?_ small
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t ⟨back, ok, took, effect⟩ => ⟨back, ok, ?_, ?_⟩
    · change _ ≤ most
      rw [List.length_append]
      exact short
    · change Appends p H _ (readLE s.mem (s.regs 3) 8)
        (readLE s.mem (s.regs 3 + 16) 8) _ _ _ at took
      rwa [base', cap'] at took
    · change GoEffect p _ H _ [(s.regs 3, 40), (readLE s.mem (s.regs 3) 8,
        (readLE s.mem (s.regs 3 + 16) 8).toNat), (s.regs 4 + 8, 32)] _ _ _ at effect
      rw [base', cap'] at effect
      exact effect.weaken (Nat.le_trans (by dsimp only [Sink.fee]; omega) price)
  outpoint I start ptr cap msg s sub same enter tab _ own _ _ short money _ record
      clear := by
    obtain ⟨enter, more, sink⟩ := reads (J := InSlice (s.regs 6) 36) needs enter sub same own
      (fun x mem => InSlice.all record.2.2 mem) (fun x mem => InSlice.all record.2.1 mem)
      fun x mem r one => InSlice.clear (fun q mem' => clear q (by
        obtain rfl := List.mem_singleton.mp mem'
        exact one)) mem
    have base' := own.holds.base
    have cap' := own.holds.room
    have size : (ShaReply.argument s.mem (s.regs 6) 36).length = 36 := by simp [ShaReply.argument]
    rw [Taproot.outpoint] at size ⊢
    refine (outPoint_run (kind := .buffer fee most) (row := s.regs 6)
      enter more.toLoans more.point more.last ⟨more.method, more.table, more.calls⟩ deep
      ⟨tab, ⟨ptr, cap, sink⟩, nofun, nofun⟩ ⟨rfl, rfl, rfl⟩
      ⟨record.1.1, fun i hi => ⟨record.1.2 i hi, .inr ⟨i, hi, rfl⟩⟩⟩ ?_
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t ⟨back, ok, took, effect⟩ => ⟨back, ok, ?_, ?_⟩
    · change _ ≤ most
      rw [List.length_append, size]
      exact short
    · change Appends p H _ (readLE s.mem (s.regs 3) 8)
        (readLE s.mem (s.regs 3 + 16) 8) _ _ _ at took
      rwa [base', cap'] at took
    · change GoEffect p _ H _ [(s.regs 3, 40), (readLE s.mem (s.regs 3) 8,
        (readLE s.mem (s.regs 3 + 16) 8).toNat), (s.regs 4 + 8, 32)] _ _ _ at effect
      rw [base', cap'] at effect
      exact effect.weaken (Nat.le_trans (by dsimp only [Sink.fee]; omega) price)
  number I start ptr cap msg s sub same enter tab _ own order _ zero type short
      money _ source clear := by
    have more := needs.widen sub same
    exact type.elim
      (fun h => more.integer more.tags.unsigned enter tab own order zero h.1 short money source
        floor (by omega) small)
      fun h => more.integer more.signed enter tab own order zero h.1 short money source floor
        (by omega) small

/-- The same for an int64. -/
theorem BufferLoans.amounts (needs : BufferLoans p lib H d most fee K first)
    (loaded : Integer.Loaded .int64 p K first) (deep : 432 ≤ depth ∧ 216 + d ≤ depth)
    (price : H.charge 8 + fee ≤ cost) : AmountRuns p lib H depth most cost K first :=
  fun I start ptr cap msg s sub same enter tab own order zero type short money source => by
    have steady : Integer.Loaded .int64 p I start :=
      ⟨linked_more loaded.1 sub same, constant_more loaded.2.1 sub same,
        constant_more loaded.2.2.1 sub same, constant_more loaded.2.2.2 sub same⟩
    exact (needs.widen sub same).integer steady enter tab own order zero type short money source
      deep.1 deep.2 price

end BtcLean.Impl.ISA.X86.Wire
