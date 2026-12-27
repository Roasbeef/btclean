import BtcLean.Impl.ISA.InSlice
import BtcLean.Impl.ISA.RV64.AmountRuns
import BtcLean.Impl.ISA.RV64.BufferRuns
import BtcLean.Impl.ISA.RV64.LinkedMore
import BtcLean.Impl.ISA.RV64.OutPointRun
import BtcLean.Impl.ISA.RV64.TxOutRun
import BtcLean.Impl.ISA.RV64.VarBytesRun
import BtcLean.Impl.ISA.RV64.WireTag
import BtcLean.Impl.ISA.Spend.SerializerOutputs
import BtcLean.Impl.ISA.TaprootMessage

/-!
  # The linked writers for a buffer on RV64

  WriteVarBytes, WriteTxOut, WriteOutPoint and binary.Write run as machine code.
  Only the pool of buffers and the allocator belong to the library. The fact about
  the Write method of the buffer is a premise, which its linked code gives.

  Checked claims:
  * The linked code gives the facts that the Taproot code needs.
  * The linked binary.Write also appends an int64 to a buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer Sink)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d most fee cost : Nat}
  {I K : Word → Prop} {first m : Memory}

/-- The code is loaded, and the library serves the calls with `d` bytes of
stack. -/
structure BufferLoans (p : Permissions) (lib : Library) (H : GoHeap) (d most fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop extends Writers p lib H d I start where
  /-- The code of WriteOutPoint. -/
  point : Linked p I start (btcdRV64WriteOutPointBase, btcdRV64WriteOutPoint)
  /-- The code of its deferred function. -/
  last : Linked p I start (btcdRV64WriteOutPointDeferBase, btcdRV64WriteOutPointDefer)
  /-- The code and the constants of binary.Write. -/
  tags : Tags p I start
  /-- The constants of binary.Write for a uint32. -/
  unsigned : Integer.Loaded .uint32 p I start
  /-- The constants of binary.Write for an int32. -/
  signed : Integer.Loaded .int32 p I start
  /-- The code of runtime.makeslice. -/
  maker : Linked p I start (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- The code of the Write method. -/
  method : Linked p I start (btcdRV64BufferWriteBase, btcdRV64BufferWrite)
  /-- The method table of the buffer. -/
  table : Constant p I start (btcdRV64WriterITabBase, btcdRV64WriterITab)
  /-- Every run of the Write method appends its input. -/
  calls : WriteRuns p lib H d most fee I start

/-- The constants of one integer for a caller with more inputs. -/
theorem Integer.Loaded.more {n : Integer} (h : Integer.Loaded n p K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : Integer.Loaded n p I m :=
  ⟨h.code.more sub same, h.type.more sub same, fun t mem => (h.bounds t mem).more sub same⟩

/-- The code and the services for a caller with more inputs. -/
theorem BufferLoans.widen (h : BufferLoans p lib H d most fee K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : BufferLoans p lib H d most fee I m where
  code t mem := (h.code t mem).more sub same
  borrow t mem := (h.borrow t mem).more sub same
  defer t mem := (h.defer t mem).more sub same
  pool := h.pool
  byte := h.byte.more sub same
  cell := h.cell.mono fun x mem => ⟨mem.1, sub x mem.2⟩
  writers t mem := (h.writers t mem).more sub same
  point := h.point.more sub same
  last := h.last.more sub same
  tags := ⟨fun t mem => (h.tags.code t mem).more sub same,
    fun t mem => (h.tags.data t mem).more sub same⟩
  unsigned := h.unsigned.more sub same
  signed := h.signed.more sub same
  maker := h.maker.more sub same
  method := h.method.more sub same
  table := h.table.more sub same
  calls := h.calls.widen sub same

/-- The addresses of a call that writes to the buffer at `o`. -/
private abbrev spot (fee most depth : Nat) (I : Word → Prop) (s : State) : Spot :=
  ⟨s.regs 2, depth, s.regs 27, s.regs 10, s.regs 11, 0, .buffer fee most, I, s.mem⟩

/-- The caller's facts about the buffer, the code and the ranges that the call
reads. -/
private theorem reads {J : Word → Prop} {start : Memory} {ptr cap base : Word}
    {msg : List UInt8} {top : Nat} {code : Array (BitVec 8)} {s : State}
    (needs : BufferLoans p lib H d most fee K first)
    (enter : GoEnter p H depth top base code I start s) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → start x = first x) (tab : s.regs 10 = btcdRV64WriterITabBase)
    (own : HeldBuffer p H ⟨s.regs 2, depth, top⟩ I (s.regs 11) ptr cap msg s.mem)
    (off : ∀ x, J x → (⟨s.regs 2, depth, top⟩ : StackArea).Off x)
    (safe : ∀ x, J x → H.Safe (s.regs 2) s.mem x)
    (clear : ∀ x, J x → ∀ r ∈ [(s.regs 11, 40), (ptr, cap.toNat)], r.2 ≤ (x - r.1).toNat) :
    Line p H (spot fee most depth (fun x => I x ∨ J x) s) top msg s.mem ∧
      Asks (spot fee most depth (fun x => I x ∨ J x) s) base s ∧
      BufferLoans p lib H d most fee (fun x => I x ∨ J x) s.mem :=
  ⟨⟨enter.frame.rebase.protect off safe, tab, ptr, cap, { own with
      head := { own.head with
        apart := fun x mem => mem.elim (own.head.apart x) fun mem => clear x mem _ (.head _) }
      data := { own.data with
        apart := fun x mem => mem.elim (own.data.apart x) fun mem =>
          clear x mem _ (.tail _ (.head _)) } }⟩,
    ⟨enter.pc, enter.even, rfl, rfl, rfl, rfl⟩,
    needs.widen (fun x mem => .inl (sub x mem))
      fun x mem => (enter.frame.same x (sub x mem)).trans (same x mem)⟩

/-- The result of a writer, as the caller of the buffer states it. -/
private theorem Sent.appends {ptr cap : Word} {msg out : List UInt8} {top n spent : Nat}
    {s t : State}
    (own : HeldBuffer p H ⟨s.regs 2, depth, top⟩ I (s.regs 11) ptr cap msg s.mem)
    (h : Sent p H (spot fee most depth K s) n spent out s t) (le : spent ≤ cost) :
    Back s t ∧ t.regs 10 = 0 ∧ Appends p H (s.regs 11) ptr cap out s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, n)]
        cost s.mem t.mem := by
  have took := h.took
  have effect := h.effect
  change Appends p H _ (readLE s.mem (s.regs 11) 8) (readLE s.mem (s.regs 11 + 16) 8) _ _ _ at took
  change GoEffect p _ H _ [(s.regs 11, 40), (readLE s.mem (s.regs 11) 8,
    (readLE s.mem (s.regs 11 + 16) 8).toNat), (s.regs 2 + 8, n)] _ _ _ at effect
  rw [own.holds.base, own.holds.room] at took effect
  exact ⟨h.back, h.ok, took, effect.weaken le⟩

/-- Every run of binary.Write with one of the integers appends its bytes to the
buffer. -/
theorem BufferLoans.integer {n : Integer} {ptr cap : Word} {msg : List UInt8} {s : State}
    (needs : BufferLoans p lib H d most fee I m) (tables : Integer.Loaded n p I m)
    (enter : GoEnter p H depth 56 btcdRV64BinaryWriteBase btcdRV64BinaryWrite I m s)
    (tab : s.regs 10 = btcdRV64WriterITabBase)
    (own : HeldBuffer p H ⟨s.regs 2, depth, 56⟩ I (s.regs 11) ptr cap msg s.mem)
    (order : s.regs 12 = btcdRV64LittleEndianITabBase) (zero : s.regs 13 = btcdRV64ZeroBase)
    (type : s.regs 14 = (Integer.type n).1) (short : msg.length + n.width ≤ most)
    (money : cost ≤ H.room s.mem) (lined : (s.regs 15).toNat % n.width = 0)
    (source : Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 15) n.width)
    (deep : d + 208 ≤ depth ∧ 400 ≤ depth) (small : H.charge n.width + fee ≤ cost) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 15) (word n.width))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        cost s.mem t.mem) s := by
  obtain ⟨line, asks, more⟩ := reads (J := fun _ => False) needs enter (fun _ mem => mem)
    (fun _ _ => rfl) tab own nofun nofun nofun
  refine (tag_run (S := spot fee most depth (fun x => I x ∨ False) s) (ptr := s.regs 15) line
    ⟨enter.pc, rfl, rfl⟩ enter.even ⟨more.method, more.table, more.calls⟩ more.pool more.tags
    (tables.more (fun _ => .inl) enter.frame.same) more.maker deep
    ⟨rfl, rfl, order, zero, type, rfl⟩
    source lined rfl short (small.trans money)).mono fun t sent => ?_
  rw [← n.argument] at sent
  exact sent.appends own small

/-- The addresses of an output record and of its script. -/
private def Record (s : State) (x : Word) : Prop :=
  InSlice (s.regs 14) 32 x ∨
    InSlice (readLE s.mem (s.regs 14 + 8) 8) (TxRead.count s.mem (s.regs 14 + 8)) x

/-- The linked code gives the facts that its callers need. -/
theorem BufferLoans.runs (needs : BufferLoans p lib H d most fee K first)
    (deep : d + 344 ≤ depth) (floor : 400 ≤ depth) (price : H.charge 8 + 4 * fee ≤ cost)
    (small : H.charge 4 + fee ≤ cost) (few : most < 2 ^ 63) :
    BufferRuns p lib H depth most cost K first where
  script I start ptr cap msg input s sub same enter tab _ own short _ size room source clear bytes
      money := by
    obtain ⟨line, asks, more⟩ := reads (J := InSlice (s.regs 13) input.length) needs enter sub same
      tab own (fun x mem => InSlice.all source.2.2 mem) (fun x mem => InSlice.all source.2.1 mem)
      fun x mem r one => InSlice.clear (fun q mem' => clear q (by
        obtain rfl := List.mem_singleton.mp mem'
        exact one)) mem
    rw [Script.Sighash.serializeScriptCode, ← List.append_assoc]
    rw [Script.Sighash.serializeScriptCode, List.length_append] at short
    refine (VarBytes.varBytes_run line asks more.toWriters ⟨more.method, more.table, more.calls⟩
      deep rfl size room source.1 ((InSlice.span source.1).mono fun _ => .inr) (size ▸ bytes)
      (by omega) (show _ ≤ most by rw [List.length_append, List.length_append]; omega)
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t sent => sent.appends own (by dsimp only [Sink.fee]; omega)
  output I start ptr cap msg s sub same enter tab _ own _ _ short money lined record clear script
      apart full := by
    obtain ⟨line, asks, more⟩ := reads (J := Record s) needs enter sub same tab own
      (fun x mem => mem.elim (InSlice.all record.2.2) (InSlice.all script.2.2))
      (fun x mem => mem.elim (InSlice.all record.2.1) (InSlice.all script.2.1))
      fun x mem r one => mem.elim
        (InSlice.clear fun q mem' => clear q (by
          obtain rfl := List.mem_singleton.mp mem'
          exact one))
        (InSlice.clear fun q mem' => apart q (by
          obtain rfl := List.mem_singleton.mp mem'
          exact one))
    exact (txOut_run line asks more.toWriters ⟨more.method, more.table, more.calls⟩ deep rfl
      ⟨record.1.1, fun i hi => ⟨record.1.2 i hi, .inr (.inl ⟨i, hi, rfl⟩)⟩⟩ lined
      ⟨script.1.1, fun i hi => ⟨script.1.2 i hi, .inr (.inr ⟨i, hi, rfl⟩)⟩⟩ full
      (show _ ≤ most by rw [List.length_append]; exact short)
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t sent => sent.appends own (by dsimp only [Sink.fee]; omega)
  outpoint I start ptr cap msg s sub same enter tab _ own _ _ short money lined record clear := by
    obtain ⟨line, asks, more⟩ := reads (J := InSlice (s.regs 14) 36) needs enter sub same tab own
      (fun x mem => InSlice.all record.2.2 mem) (fun x mem => InSlice.all record.2.1 mem)
      fun x mem r one => InSlice.clear (fun q mem' => clear q (by
        obtain rfl := List.mem_singleton.mp mem'
        exact one)) mem
    rw [Taproot.outpoint]
    exact (outPoint_run line asks more.toWriters ⟨more.method, more.table, more.calls⟩ more.point
      more.last (show d + 208 ≤ depth by omega) rfl
      ⟨record.1.1, fun i hi => ⟨record.1.2 i hi, .inr ⟨i, hi, rfl⟩⟩⟩ lined short
      (Nat.le_trans (by dsimp only [Sink.fee]; omega) money)).mono
      fun t sent => sent.appends own (by dsimp only [Sink.fee]; omega)
  number I start ptr cap msg s sub same enter tab _ own order _ zero type short money lined source
      _ := by
    have more := needs.widen sub same
    exact type.elim
      (fun h => more.integer more.unsigned enter tab own order zero h.1 short money lined source
        ⟨by omega, floor⟩ small)
      fun h => more.integer more.signed enter tab own order zero h.1 short money lined source
        ⟨by omega, floor⟩ small

/-- The same for an int64. -/
theorem BufferLoans.amounts (needs : BufferLoans p lib H d most fee K first)
    (loaded : Integer.Loaded .int64 p K first) (deep : d + 208 ≤ depth ∧ 400 ≤ depth)
    (price : H.charge 8 + fee ≤ cost) : AmountRuns p lib H depth most cost K first :=
  fun _ _ _ _ _ _ sub same enter tab own order zero type short money lined source =>
    (needs.widen sub same).integer (loaded.more sub same) enter tab own order zero type short money
      lined source deep price

end BtcLean.Impl.ISA.RV64.Wire
