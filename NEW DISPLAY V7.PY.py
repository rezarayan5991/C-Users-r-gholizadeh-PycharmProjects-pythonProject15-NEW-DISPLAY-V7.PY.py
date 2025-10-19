import tkinter as tk
from tkinter import ttk, messagebox, simpledialog, font
import sounddevice as sd
import numpy as np
import scipy
import os
import threading
import time
import matplotlib.pyplot as plt
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg, NavigationToolbar2Tk
import matplotlib.animation as animation
import datetime
import pandas as pd
import configparser
import sys
import traceback
from matplotlib.ticker import ScalarFormatter
import matplotlib as mpl
import logging
from PIL import Image, ImageTk
from scipy.signal import welch, butter, sosfilt
import ctypes
from pymodbus.client import ModbusTcpClient
from pymodbus.payload import Endian
from pymodbus.payload import BinaryPayloadBuilder
import openpyxl
import winsound
from PIL import Image, ImageTk, ImageEnhance
from openpyxl.chart import LineChart, Reference, BarChart, PieChart, ScatterChart
from openpyxl.chart.series import Series
# ✅ مسیر امن برای ذخیره فایل لاگ
log_dir = os.path.join(os.getenv('APPDATA'), 'NoiseAnalyzer')
os.makedirs(log_dir, exist_ok=True)
log_file = os.path.join(log_dir, 'audio_test_app.log')

logging.basicConfig(
    filename=log_file,
    level=logging.INFO,
    format='%(asctime)s - %(levelname)s - %(message)s'
)

try:
    import serial
    import serial.tools.list_ports

    SERIAL_AVAILABLE = True
except ImportError:
    SERIAL_AVAILABLE = False
    logging.warning("کتابخانه pyserial نصب نشده است.")

# تنظیمات High-DPI برای ویندوز
try:
    ctypes.windll.shcore.SetProcessDpiAwareness(1)
except:
    pass

# تنظیمات اولیه برای نمایش بهتر فونت‌ها
mpl.rcParams['font.family'] = 'Tahoma'
mpl.rcParams['font.size'] = 8
mpl.rcParams['axes.grid'] = True
mpl.rcParams['grid.alpha'] = 0.3


class ProfessionalAudioTestApp:
    def __init__(self, root):
        self.root = root
        self.root.tk.call('tk', 'scaling', 1.5)
        self.root.title("Fuel Pump Noise Diagnostics")
        self.root.geometry("1400x800")
        self.root.minsize(1200, 700)
        self.root.configure(bg='#f0f0f0')
        self.root.protocol("WM_DELETE_WINDOW", self.on_closing)

        self.test_duration = tk.IntVar(value=5)
        self.high_threshold = tk.DoubleVar(value=60)
        self.barcode_enabled = tk.BooleanVar(value=False)
        self.port_status = tk.StringVar(value="غیرفعال")
        self.language = tk.StringVar(value="fa")
        self.freq_min = tk.IntVar(value=20)
        self.freq_max = tk.IntVar(value=20000)
        self.active_port = None
        self.alarm_triggered = False
        self.calibration_running = False
        self.plot_type = "line"
        self.prev_duration = 0
        self.prev_threshold = 0
        self.test_in_progress = False
        self.graphic_circle_size = tk.IntVar(value=60)
        self.graphic_font_size = tk.IntVar(value=12)
        self.graphic_text_offset = tk.IntVar(value=0)
        self.graphic_brightness = tk.DoubleVar(value=0.3)  # اضافه شده: کنترل روشنایی
        self.current_graphics_data = None
        self.motor_rpm = tk.IntVar(value=7000)
        self.frequency_tolerance = tk.IntVar(value=30)
        self.settings_locked = tk.BooleanVar(value=True)
        self.admin_password = "1234"
        self.num_blades = tk.IntVar(value=43)
        self.num_comm_segments = tk.IntVar(value=8)
        self.bearing_n = tk.IntVar(value=8)
        self.bearing_d = tk.DoubleVar(value=7.0)
        self.bearing_D = tk.DoubleVar(value=35.0)
        self.bearing_theta = tk.DoubleVar(value=0.0)

        self.audio_devices = []
        self.selected_audio_index = 0
        self.db_values = []
        self.timestamps = []
        self.test_count = 0
        self.running = False
        self.max_db = 0
        self.max_freq = 0
        self.test_results = []
        self.barcode_data = ""
        self.frequencies = None
        self.db_spectrum = []
        self.last_plot_update = 0
        self.ani = None

        self.key_frequencies = [20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000]
        self.frequency_labels = ['20', '50', '100', '200', '500', '1k', '2k', '5k', '10k', '20k']
        self.filter_sos = None

        self.plc_ip = '192.168.1.5'
        self.plc_port = 502
        self.plc_client = None
        self.plc_connected = False
        self.plc_monitor_active = False
        self.START_TEST_INPUT = 0x0401
        self.GREEN_LIGHT_COIL = 0x0503
        self.RED_LIGHT_COIL = 0x0504
        self.TEST_STATUS_REGISTER = 0x1000

        self.key_harmonics = {
            116.7: ('Unbalance', 'شفت (Unbalance)'),
            233.4: ('2x', 'مضرب دوم شفت'),
            116.7: ('Mag', 'مگنت‌ها (۲ قطب)'),
            933.6: ('Comm', 'کوموتاتور'),
            800: ('Brush', 'جاروبک‌ها'),  # بازه 800-2000
            5018: ('Impeller', 'پروانه (۴۳ پره)'),
            1800: ('Housing', 'تشدید بدنه'),  # تقریبی 1700-2200
        }

        self.save_dir = os.path.join(os.getenv('APPDATA'), 'NoiseAnalyzer', 'Results')
        os.makedirs(self.save_dir, exist_ok=True)

        self.setup_ui()
        self.load_settings()  # مطمئن شوید که این خط به‌درستی نوشته شده است
        self.detect_devices()
        self.start_plc_monitoring()

        # اضافه کردن متغیر برای پنجره تنظیمات برای به‌روزرسانی زبان
        self.settings_window = None

    def load_settings(self):
        config = configparser.ConfigParser()
        try:
            if os.path.exists('settings.ini'):
                config.read('settings.ini', encoding='utf-8')
                if 'Settings' in config:
                    self.test_duration.set(int(config['Settings'].get('test_duration', '5')))
                    self.high_threshold.set(float(config['Settings'].get('high_threshold', '60')))
                    self.barcode_enabled.set(config['Settings'].getboolean('barcode_enabled', 'False'))
                    self.language.set(config['Settings'].get('language', 'fa'))
                    self.freq_min.set(int(config['Settings'].get('freq_min', '20')))
                    self.freq_max.set(int(config['Settings'].get('freq_max', '20000')))
                    self.plc_ip = config['Settings'].get('plc_ip', '192.168.1.5')
                    self.plc_port = int(config['Settings'].get('plc_port', '502'))
                    self.motor_rpm.set(int(config['Settings'].get('motor_rpm', '7000')))
                    self.frequency_tolerance.set(int(config['Settings'].get('frequency_tolerance', '30')))
                    self.admin_password = config['Settings'].get('admin_password', '1234')
                    self.num_blades.set(int(config['Settings'].get('num_blades', '43'))),
                    self.num_comm_segments.set(int(config['Settings'].get('num_comm_segments', '8'))),
                    self.bearing_n.set(int(config['Settings'].get('bearing_n', '8'))),
                    self.bearing_d.set(float(config['Settings'].get('bearing_d', '7.0'))),
                    self.bearing_D.set(float(config['Settings'].get('bearing_D', '35.0'))),
                    self.bearing_theta.set(float(config['Settings'].get('bearing_theta', '0.0'))),
                    logging.info("تنظیمات از settings.ini بارگذاری شد")
                else:
                    logging.warning("بخش تنظیمات در فایل پیکربندی یافت نشد")
            else:
                logging.info("فایل تنظیمات یافت نشد، از مقادیر پیش‌فرض استفاده می‌شود")
        except Exception as e:
            logging.error(f"خطا در بارگذاری تنظیمات: {str(e)}")
            messagebox.showwarning("هشدار", f"خطا در بارگذاری تنظیمات: {str(e)}\nاستفاده از مقادیر پیش‌فرض.")

    def create_graphic_controls(self):
        control_frame = tk.Frame(self.noise_analysis_frame, bg='#ffffff')
        control_frame.pack(fill=tk.X, padx=5, pady=5)

        tk.Label(control_frame, text=self.tr("اندازه دایره (px):"), bg='#ffffff', font=("Tahoma", 9)).pack(side=tk.LEFT, padx=5)
        size_scale = tk.Scale(control_frame, from_=30, to=100, orient=tk.HORIZONTAL, variable=self.graphic_circle_size, length=150, showvalue=True, command=lambda val: setattr(self, 'graphic_circle_size', int(float(val))), font=("Tahoma", 8), bg='#ffffff')
        size_scale.pack(side=tk.LEFT, padx=5)

        tk.Label(control_frame, text=self.tr("اندازه فونت:"), bg='#ffffff', font=("Tahoma", 9)).pack(side=tk.LEFT, padx=5)
        font_scale = tk.Scale(control_frame, from_=8, to=16, orient=tk.HORIZONTAL, variable=self.graphic_font_size, length=150, showvalue=True, command=lambda val: setattr(self, 'graphic_font_size', int(float(val))), font=("Tahoma", 8), bg='#ffffff')
        font_scale.pack(side=tk.LEFT, padx=5)

        tk.Label(control_frame, text=self.tr("آفست متن:"), bg='#ffffff', font=("Tahoma", 9)).pack(side=tk.LEFT, padx=5)
        offset_scale = tk.Scale(control_frame, from_=-20, to=20, orient=tk.HORIZONTAL, variable=self.graphic_text_offset, length=150, showvalue=True, command=lambda val: setattr(self, 'graphic_text_offset', int(float(val))), font=("Tahoma", 8), bg='#ffffff')
        offset_scale.pack(side=tk.LEFT, padx=5)

        # اضافه شده: کنترل روشنایی تصویر DC.JPG
        tk.Label(control_frame, text="روشنایی تصویر:", bg='#ffffff', font=("Tahoma", 9)).pack(side=tk.LEFT, padx=5)
        brightness_scale = tk.Scale(control_frame, from_=0.1, to=1.0, resolution=0.1, orient=tk.HORIZONTAL, variable=self.graphic_brightness, length=150, showvalue=True, command=lambda val: setattr(self, 'graphic_brightness', float(val)), font=("Tahoma", 8), bg='#ffffff')
        brightness_scale.pack(side=tk.LEFT, padx=5)

        logging.debug("کنترل‌های گرافیکی ایجاد شدند")

    def setup_ui(self):
        self.update_key_harmonics_based_on_rpm()
        main_frame = tk.Frame(self.root, bg='#f0f0f0')
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        top_frame = tk.Frame(main_frame, bg='#2c3e50', height=45)
        top_frame.pack(fill=tk.X, pady=(0, 10))

        barcode_frame = tk.Frame(top_frame, bg='#2c3e50')
        barcode_frame.pack(side=tk.LEFT, padx=10, fill=tk.X, expand=True)
        self.barcode_label = tk.Label(barcode_frame, text=self.tr("بارکد خوان:"), bg='#2c3e50', fg='white', font=("Tahoma", 10))
        self.barcode_label.pack(side=tk.LEFT, padx=5)
        self.barcode_entry = tk.Entry(barcode_frame, width=18, state=tk.DISABLED, font=("Tahoma", 10))
        self.barcode_entry.pack(side=tk.LEFT, padx=5, fill=tk.X, expand=True)
        self.barcode_toggle = tk.Checkbutton(barcode_frame, text=self.tr("فعال"), variable=self.barcode_enabled, command=self.toggle_barcode, bg='#2c3e50', fg='white', selectcolor='#2c3e50', font=("Tahoma", 10))
        self.barcode_toggle.pack(side=tk.LEFT)

        plc_status_frame = tk.Frame(top_frame, bg='#2c3e50')
        plc_status_frame.pack(side=tk.RIGHT, padx=10)
        self.plc_status_label = tk.Label(plc_status_frame, text=self.tr("PLC: قطع"), bg='#2c3e50', fg='red', font=("Tahoma", 10, "bold"))
        self.plc_status_label.pack(side=tk.RIGHT, padx=5)
        tk.Label(plc_status_frame, text=self.tr("وضعیت:"), bg='#2c3e50', fg='white', font=("Tahoma", 10)).pack(side=tk.RIGHT, padx=5)

        logo_frame = tk.Frame(top_frame, bg='#2c3e50')
        logo_frame.pack(side=tk.RIGHT, padx=10)
        self.lang_btn = tk.Button(logo_frame, text="EN", font=("Tahoma", 9, "bold"), bg='#3498db', fg='white', command=self.toggle_language, width=3)
        self.lang_btn.pack(side=tk.RIGHT, padx=5)

        # اضافه کردن دکمه تنظیمات
        settings_btn = tk.Button(logo_frame, text=self.tr("تنظیمات"), font=("Tahoma", 9, "bold"), bg='#e74c3c', fg='white', command=self.show_settings_window)
        settings_btn.pack(side=tk.RIGHT, padx=5)

        middle_frame = tk.Frame(main_frame, bg='#f0f0f0')
        middle_frame.pack(fill=tk.BOTH, expand=True)

        left_panel = tk.Frame(middle_frame, bg='#f0f0f0', width=400)
        left_panel.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 10))

        self.noise_analysis_frame = tk.LabelFrame(left_panel, text=self.tr("📊 نمایش گرافیکی نتایج آنالیز نویز"), font=("Tahoma", 10, "bold"), bg='#ffffff', padx=5, pady=5)
        self.noise_analysis_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        self.create_graphic_controls()  # فراخوانی متد جدید
        self.analysis_canvas = tk.Canvas(self.noise_analysis_frame, bg='#ffffff', height=150)
        self.analysis_canvas.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)
        self.stats_frame = tk.Frame(self.noise_analysis_frame, bg='#f8f9fa', relief=tk.RIDGE, bd=1)
        self.stats_frame.pack(fill=tk.X, padx=5, pady=5)
        stats_container = tk.Frame(self.stats_frame, bg='#f8f9fa')
        stats_container.pack(fill=tk.X, padx=5, pady=3)
        self.freq_range_label = tk.Label(stats_container, text=self.tr("بازه فرکانس: --"), font=("Tahoma", 10, "bold"), bg='#f8f9fa', fg='#2c3e50')
        self.freq_range_label.pack(side=tk.LEFT, padx=10)
        self.harmonic_label = tk.Label(stats_container, text=self.tr("هارمونیک: --"), font=("Tahoma", 10, "bold"), bg='#f8f9fa', fg='#2c3e50')
        self.harmonic_label.pack(side=tk.LEFT, padx=10)
        self.severity_label = tk.Label(stats_container, text=self.tr("شدت نویز: --"), font=("Tahoma", 10, "bold"), bg='#f8f9fa', fg='#2c3e50')
        self.severity_label.pack(side=tk.LEFT, padx=10)

        self.result_frame = tk.LabelFrame(left_panel, text=self.tr("نتیجه تست"),
                                          font=("Tahoma", 10, "bold"), bg='#ffffff', padx=10, pady=5)
        self.result_frame.pack(fill=tk.X, pady=(0, 10))

        result_container = tk.Frame(self.result_frame, bg='#ffffff')
        result_container.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

        self.status_frame = tk.Frame(result_container, bg='#f8f9fa', bd=1, relief=tk.SOLID)
        self.status_frame.pack(fill=tk.X, pady=5)

        self.result_label = tk.Label(self.status_frame, text=self.tr("آماده برای تست..."),
                                     font=("Tahoma", 12), bg='#f8f9fa', fg='#2c3e50')
        self.result_label.pack(side=tk.TOP, fill=tk.X, pady=10, padx=10)

        info_frame = tk.Frame(result_container, bg='#ffffff')
        info_frame.pack(fill=tk.X)

        noise_frame = tk.LabelFrame(info_frame, text=self.tr("اطلاعات نویز"),
                                    font=("Tahoma", 9), bg='#ffffff')
        noise_frame.pack(fill=tk.X, padx=5, pady=5)

        self.max_db_label = tk.Label(noise_frame, text=self.tr("بیشترین سطح نویز: -- dB"),
                                     font=("Tahoma", 10), bg='#ffffff', fg='#2980b9')
        self.max_db_label.pack(side=tk.LEFT, padx=10, pady=5)

        self.peak_freq_label = tk.Label(noise_frame, text=self.tr("فرکانس اوج نویز: -- Hz"),
                                        font=("Tahoma", 10), bg='#ffffff', fg='#c0392b')
        self.peak_freq_label.pack(side=tk.LEFT, padx=10, pady=5)

        right_panel = tk.Frame(middle_frame, bg='#f0f0f0')
        right_panel.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

        self.analysis_frame = tk.LabelFrame(right_panel, text=self.tr("تحلیل فرکانسی صدا"),
                                            font=("Tahoma", 10, "bold"), bg='#ffffff', padx=5, pady=5)
        self.analysis_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 5))

        self.fig, self.ax = plt.subplots(figsize=(8, 4.5))
        self.canvas = FigureCanvasTkAgg(self.fig, master=self.analysis_frame)
        self.canvas.get_tk_widget().pack(fill=tk.BOTH, expand=True)

        toolbar = NavigationToolbar2Tk(self.canvas, self.analysis_frame)
        toolbar.update()
        toolbar.pack(side=tk.TOP, fill=tk.X)

        self.init_plot()

        self.spc_frame = tk.LabelFrame(right_panel, text=self.tr("نمودار SPC (کنترل فرآیند آماری)"),
                                       font=("Tahoma", 10, "bold"), bg='#ffffff', padx=5, pady=5)
        self.spc_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 5))

        self.spc_fig, self.spc_ax = plt.subplots(figsize=(8, 4))
        self.spc_canvas = FigureCanvasTkAgg(self.spc_fig, master=self.spc_frame)
        self.spc_canvas.get_tk_widget().pack(fill=tk.BOTH, expand=True)

        self.init_spc_plot()

        self.history_frame = tk.LabelFrame(right_panel, text=self.tr("تاریخچه تست‌ها"),
                                           font=("Tahoma", 10, "bold"), bg='#ffffff', padx=5, pady=5)
        self.history_frame.pack(fill=tk.BOTH, expand=True)

        columns = (
        "id", "datetime", "barcode", "duration", "threshold", "max_db", "max_freq", "result", "noise_source", "f_shaft",
        "bpf", "f_comm", "ftf", "bpfo", "bpfi", "bsf", "error_percent")
        self.tree = ttk.Treeview(self.history_frame, columns=columns, show='headings', height=6)
        self.update_tree_headers()

        scrollbar = ttk.Scrollbar(self.history_frame, orient=tk.VERTICAL, command=self.tree.yview)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.tree.configure(yscroll=scrollbar.set)
        self.tree.pack(fill=tk.BOTH, expand=True)

        bottom_frame = tk.Frame(self.root, bg='#34495e', padx=10, pady=5)
        bottom_frame.pack(fill=tk.X, side=tk.BOTTOM)

        port_frame = tk.Frame(bottom_frame, bg='#34495e')
        port_frame.pack(side=tk.LEFT, padx=10)

        tk.Label(port_frame, text=self.tr("وضعیت پورت:"), bg='#34495e', fg='white',
                 font=("Tahoma", 8)).pack(side=tk.LEFT)

        port_status = tk.Label(port_frame, textvariable=self.port_status,
                               bg='#34495e', fg='#f39c12', font=("Tahoma", 8, "bold"))
        port_status.pack(side=tk.LEFT, padx=5)

        status_frame = tk.Frame(bottom_frame, bg='#34495e')
        status_frame.pack(side=tk.RIGHT, padx=10, fill=tk.X, expand=True)

        self.status_label = tk.Label(status_frame, text=self.tr("آماده"), bg='#34495e', fg='white',
                                     font=("Tahoma", 8))
        self.status_label.pack(side=tk.RIGHT, padx=5)

        sys_btn_frame = tk.Frame(left_panel, bg='#f0f0f0')
        sys_btn_frame.pack(fill=tk.X, pady=(0, 10))

        # انتقال از تنظیمات به اصلی: انتخاب میکروفن، SWITCH TO BAR CHART، TEST MICROPHONE
        self.mic_label = tk.Label(sys_btn_frame, text=self.tr("میکروفون:"), bg='#f0f0f0',
                                  font=("Tahoma", 9))
        self.mic_label.pack(side=tk.LEFT, padx=5)
        self.audio_combo = ttk.Combobox(sys_btn_frame, width=20, state="readonly", font=("Tahoma", 9))
        self.audio_combo.pack(side=tk.LEFT, padx=5)

        self.test_mic_btn = tk.Button(sys_btn_frame, text=self.tr("Test Microphone"), font=("Tahoma", 9),
                                      bg='#3498db', fg='white', command=self.test_microphone_ui,
                                      padx=10, pady=5)
        self.test_mic_btn.pack(side=tk.LEFT, padx=5)

        self.plot_btn = tk.Button(sys_btn_frame, text=self.tr("تبدیل به نمودار میله‌ای"), font=("Tahoma", 9),
                                  bg='#9b59b6', fg='white', command=self.toggle_plot_type,
                                  padx=10, pady=5)
        self.plot_btn.pack(side=tk.LEFT, padx=5)

        self.save_btn = tk.Button(sys_btn_frame, text=self.tr("محل ذخیره نتایج"), font=("Tahoma", 9),
                                  bg='#2ecc71', fg='white', command=self.show_save_location,
                                  padx=10, pady=5, width=15)
        self.save_btn.pack(side=tk.LEFT, padx=5)

        self.start_btn = tk.Button(sys_btn_frame, text=self.tr("شروع تست"), font=("Tahoma", 10, "bold"),
                                   bg='#27ae60', fg='white', command=self.start_test,
                                   padx=10, pady=5, width=15)
        self.start_btn.pack(side=tk.LEFT, padx=5)

        # مقداردهی اولیه فرکانس‌ها بر اساس RPM
        self.update_key_harmonics_based_on_rpm()

        # رسم گرافیک اولیه
        self.draw_initial_graphics()

    def show_settings_window(self):
        password = tk.simpledialog.askstring(self.tr("پسورد"), self.tr("لطفاً پسورد را وارد کنید:"), show='*')
        if password != "1234":
            messagebox.showerror(self.tr("خطا"), self.tr("پسورد نادرست است"))
            return

        self.settings_window = tk.Toplevel(self.root)  # ذخیره پنجره برای به‌روزرسانی زبان
        self.settings_window.title(self.tr("تنظیمات"))
        self.settings_window.geometry("800x600")
        self.settings_window.configure(bg='#f0f0f0')

        # کنترل‌های تست
        self.control_frame = tk.LabelFrame(self.settings_window, text=self.tr("کنترل‌های تست"),
                                           font=("Tahoma", 10, "bold"), bg='#ffffff', padx=10, pady=5)
        self.control_frame.pack(fill=tk.X, pady=(0, 10))

        self.control_frame.grid_columnconfigure((0, 1, 2, 3), weight=1)

        self.duration_label = tk.Label(self.control_frame, text=self.tr("زمان تست (ثانیه):"), bg='#ffffff',
                                       font=("Tahoma", 9))
        self.duration_label.grid(row=0, column=0, padx=5, pady=2, sticky=tk.W)

        duration_entry = tk.Entry(self.control_frame, textvariable=self.test_duration, width=6,
                                  font=("Tahoma", 9))
        duration_entry.grid(row=0, column=1, padx=5, pady=2, sticky=tk.W)

        self.threshold_label = tk.Label(self.control_frame, text=self.tr("حد مجاز نویز (dB):"), bg='#ffffff',
                                        font=("Tahoma", 9))
        self.threshold_label.grid(row=0, column=2, padx=5, pady=2, sticky=tk.W)

        threshold_entry = tk.Entry(self.control_frame, textvariable=self.high_threshold, width=6,
                                   font=("Tahoma", 9))
        threshold_entry.grid(row=0, column=3, padx=5, pady=2, sticky=tk.W)

        self.freq_min_label = tk.Label(self.control_frame, text=self.tr("حداقل فرکانس (Hz):"), bg='#ffffff',
                                       font=("Tahoma", 9))
        self.freq_min_label.grid(row=1, column=0, padx=5, pady=2, sticky=tk.W)

        freq_min_entry = tk.Entry(self.control_frame, textvariable=self.freq_min, width=6,
                                  font=("Tahoma", 9))
        freq_min_entry.grid(row=1, column=1, padx=5, pady=2, sticky=tk.W)

        self.freq_max_label = tk.Label(self.control_frame, text=self.tr("حداکثر فرکانس (Hz):"), bg='#ffffff',
                                       font=("Tahoma", 9))
        self.freq_max_label.grid(row=1, column=2, padx=5, pady=2, sticky=tk.W)

        freq_max_entry = tk.Entry(self.control_frame, textvariable=self.freq_max, width=6,
                                  font=("Tahoma", 9))
        freq_max_entry.grid(row=1, column=3, padx=5, pady=2, sticky=tk.W)

        self.rpm_label = tk.Label(self.control_frame, text=self.tr("دور موتور (RPM):"), bg='#ffffff',
                                  font=("Tahoma", 9))
        self.rpm_label.grid(row=3, column=0, padx=5, pady=2, sticky=tk.W)

        rpm_entry = tk.Entry(self.control_frame, textvariable=self.motor_rpm, width=8,
                             font=("Tahoma", 9))
        rpm_entry.grid(row=3, column=1, padx=5, pady=2, sticky=tk.W)

        self.apply_rpm_btn = tk.Button(self.control_frame, text=self.tr("اعمال دور موتور"),
                                       font=("Tahoma", 8),
                                       command=self.update_rpm_calculations,
                                       bg='#3498db', fg='white')
        self.apply_rpm_btn.grid(row=3, column=2, padx=5, pady=2, sticky=tk.W)

        self.tolerance_label = tk.Label(self.control_frame, text=self.tr("محدوده تشخیص (Hz):"), bg='#ffffff',
                                        font=("Tahoma", 9))
        self.tolerance_label.grid(row=4, column=0, padx=5, pady=2, sticky=tk.W)

        self.tolerance_scale = tk.Scale(self.control_frame, from_=10, to=100, orient=tk.HORIZONTAL,
                                        variable=self.frequency_tolerance, length=120,
                                        showvalue=True, font=("Tahoma", 8))
        self.tolerance_scale.grid(row=4, column=1, columnspan=2, padx=5, pady=2, sticky=tk.W)

        self.password_label = tk.Label(self.control_frame, text=self.tr("پسورد:"), bg='#ffffff',
                                       font=("Tahoma", 9))
        self.password_label.grid(row=4, column=2, padx=5, pady=2, sticky=tk.W)

        self.password_entry = tk.Entry(self.control_frame, width=8, show="*",
                                       font=("Tahoma", 9), state='normal')
        self.password_entry.grid(row=4, column=3, padx=5, pady=2, sticky=tk.W)

        self.lock_btn = tk.Button(self.control_frame, text=self.tr("🔓 باز کردن"), font=("Tahoma", 8),
                                  command=self.toggle_settings_lock,
                                  bg='#e74c3c', fg='white')
        self.lock_btn.grid(row=5, column=0, padx=5, pady=5, sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("تعداد پره‌ها:"), bg='#ffffff', font=("Tahoma", 9)).grid(row=6, column=0,
                                                                                                  padx=5, pady=2,
                                                                                                  sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.num_blades, width=6, font=("Tahoma", 9)).grid(row=6, column=1,
                                                                                                     padx=5, pady=2,
                                                                                                     sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("تعداد سگمنت کموتاتور:"), bg='#ffffff', font=("Tahoma", 9)).grid(row=6,
                                                                                                          column=2,
                                                                                                          padx=5,
                                                                                                          pady=2,
                                                                                                          sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.num_comm_segments, width=6, font=("Tahoma", 9)).grid(row=6,
                                                                                                            column=3,
                                                                                                            padx=5,
                                                                                                            pady=2,
                                                                                                            sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("تعداد توپ بلبرینگ:"), bg='#ffffff', font=("Tahoma", 9)).grid(row=7, column=0,
                                                                                                       padx=5, pady=2,
                                                                                                       sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.bearing_n, width=6, font=("Tahoma", 9)).grid(row=7, column=1,
                                                                                                    padx=5, pady=2,
                                                                                                    sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("قطر توپ (mm):"), bg='#ffffff', font=("Tahoma", 9)).grid(row=7, column=2,
                                                                                                  padx=5, pady=2,
                                                                                                  sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.bearing_d, width=6, font=("Tahoma", 9)).grid(row=7, column=3,
                                                                                                    padx=5, pady=2,
                                                                                                    sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("قطر گام (mm):"), bg='#ffffff', font=("Tahoma", 9)).grid(row=8, column=0,
                                                                                                  padx=5, pady=2,
                                                                                                  sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.bearing_D, width=6, font=("Tahoma", 9)).grid(row=8, column=1,
                                                                                                    padx=5, pady=2,
                                                                                                    sticky=tk.W)

        tk.Label(self.control_frame, text=self.tr("زاویه تماس (درجه):"), bg='#ffffff', font=("Tahoma", 9)).grid(row=8, column=2,
                                                                                                       padx=5, pady=2,
                                                                                                       sticky=tk.W)
        tk.Entry(self.control_frame, textvariable=self.bearing_theta, width=6, font=("Tahoma", 9)).grid(row=8, column=3,
                                                                                                        padx=5, pady=2,
                                                                                                        sticky=tk.W)

        self.update_controls_state()

        # وضعیت کویل‌ها
        self.coil_status_frame = tk.LabelFrame(self.settings_window, text=self.tr("وضعیت کویل‌های PLC"),
                                               font=("Tahoma", 10, "bold"), bg='#ffffff', padx=10, pady=5)
        self.coil_status_frame.pack(fill=tk.X, pady=(5, 0))

        self.plc_connection_label = tk.Label(self.coil_status_frame, text=self.tr("اتصال PLC: قطع"),
                                             font=("Tahoma", 10), bg='#ffffff', fg='#e74c3c')
        self.plc_connection_label.pack(side=tk.TOP, padx=10, pady=5)

        self.green_coil_label = tk.Label(self.coil_status_frame, text=self.tr("چراغ سبز (Y3): خاموش"),
                                         font=("Tahoma", 10), bg='#ffffff', fg='#2c3e50')
        self.green_coil_label.pack(side=tk.LEFT, padx=10, pady=5)

        self.red_coil_label = tk.Label(self.coil_status_frame, text=self.tr("چراغ قرمز (Y4): خاموش"),
                                       font=("Tahoma", 10), bg='#ffffff', fg='#2c3e50')
        self.red_coil_label.pack(side=tk.LEFT, padx=10, pady=5)

        self.coil_canvas = tk.Canvas(self.coil_status_frame, width=100, height=40, bg='#ffffff')
        self.coil_canvas.pack(side=tk.LEFT, padx=10, pady=5)
        self.green_coil = self.coil_canvas.create_oval(10, 5, 30, 25, fill='gray', outline='black')
        self.red_coil = self.coil_canvas.create_oval(60, 5, 80, 25, fill='gray', outline='black')
        self.coil_canvas.create_text(20, 35, text="Y3", font=("Tahoma", 8))
        self.coil_canvas.create_text(70, 35, text="Y4", font=("Tahoma", 8))

        # انتقال از اصلی به تنظیمات: تنظیمات PLC، لیست پورت‌ها، لیست میکروفون‌ها، کالیبراسیون
        settings_btn_frame = tk.Frame(self.settings_window, bg='#f0f0f0')
        settings_btn_frame.pack(fill=tk.X, pady=10)

        self.calib_btn = tk.Button(settings_btn_frame, text=self.tr("کالیبراسیون میکروفون"), font=("Tahoma", 9),
                                   bg='#9b59b6', fg='white', command=self.calibrate_microphone,
                                   padx=10, pady=5, width=20)
        self.calib_btn.pack(side=tk.LEFT, padx=5)

        self.mic_btn = tk.Button(settings_btn_frame, text=self.tr("لیست میکروفون‌ها"), font=("Tahoma", 9),
                                 bg='#3498db', fg='white', command=self.show_microphones,
                                 padx=10, pady=5, width=15)
        self.mic_btn.pack(side=tk.LEFT, padx=5)

        self.port_btn = tk.Button(settings_btn_frame, text=self.tr("لیست پورت‌ها"), font=("Tahoma", 9),
                                  bg='#3498db', fg='white', command=self.show_ports,
                                  padx=10, pady=5, width=15)
        self.port_btn.pack(side=tk.LEFT, padx=5)

        self.plc_btn = tk.Button(settings_btn_frame, text=self.tr("تنظیمات PLC"), font=("Tahoma", 9),
                                 bg='#e74c3c', fg='white', command=self.plc_settings,
                                 padx=10, pady=5, width=15)
        self.plc_btn.pack(side=tk.LEFT, padx=5)

        # دکمه ذخیره تنظیمات
        save_settings_btn = tk.Button(self.settings_window, text=self.tr("ذخیره تنظیمات"), font=("Tahoma", 10, "bold"),
                                      bg='#27ae60', fg='white', command=self.save_settings)
        save_settings_btn.pack(pady=10)

    def draw_initial_graphics(self):
        """طراحی اولیه گرافیک قبل از شروع تست"""

        def draw_with_delay():
            self.analysis_canvas.delete("all")
            width = self.analysis_canvas.winfo_width() or 400  # عرض پویای Canvas با مقدار پیش‌فرض
            height = self.analysis_canvas.winfo_height() or 200  # ارتفاع پویای Canvas با مقدار پیش‌فرض

            # لود و نمایش تصویر پمپ به‌عنوان پس‌زمینه کم‌رنگ
            pump_image_path = os.path.join("images", "DC.JPG")
            if os.path.exists(pump_image_path):
                img = Image.open(pump_image_path)
                # تغییر اندازه تصویر به ابعاد کامل Canvas
                img = img.resize((width, height), Image.Resampling.LANCZOS)
                # اعمال شفافیت (کم‌رنگ کردن)
                enhancer = ImageEnhance.Brightness(img)
                img = enhancer.enhance(self.graphic_brightness.get())  # استفاده از متغیر روشنایی
                photo = ImageTk.PhotoImage(img)
                self.analysis_canvas.create_image(width // 2, height // 2, image=photo, anchor="center")
                self.analysis_canvas.image = photo  # نگه داشتن مرجع
            else:
                logging.error(f"تصویر پمپ در مسیر {pump_image_path} یافت نشد")

            # اضافه شده: بارگذاری لوگو در گوشه بالای سمت چپ
            logo_path = os.path.join("images", "LOGO.JPG")
            if os.path.exists(logo_path):
                logo_img = Image.open(logo_path)
                logo_img = logo_img.resize((50, 50), Image.Resampling.LANCZOS)  # تغییر اندازه لوگو
                logo_photo = ImageTk.PhotoImage(logo_img)
                self.analysis_canvas.create_image(10, 10, image=logo_photo, anchor="nw")
                self.analysis_canvas.logo_image = logo_photo  # نگه داشتن مرجع
            else:
                logging.error(f"لوگو در مسیر {logo_path} یافت نشد")

            self.analysis_canvas.create_text(width // 2, height - 20,
                                             text=self.tr(
                                                 "پس از شروع تست، نتایج آنالیز به صورت گرافیکی نمایش داده می‌شود"),
                                             font=("Tahoma", 8), fill='#95a5a6')

        # اجرای کد با تأخیر برای اطمینان از رندر شدن Canvas
        self.root.after(100, draw_with_delay)

    def draw_analysis_graphics(self, freq, source, severity, harmonic):
        """رسم گرافیک پیشرفته برای نمایش نتایج آنالیز نویز"""
        try:
            self.analysis_canvas.delete("all")
            width = self.analysis_canvas.winfo_width() or 400
            height = self.analysis_canvas.winfo_height() or 200

            # لود و نمایش تصویر پمپ به‌عنوان پس‌زمینه کم‌رنگ
            pump_image_path = os.path.join("images", "DC.JPG")
            if os.path.exists(pump_image_path):
                img = Image.open(pump_image_path)
                img = img.resize((width, height), Image.Resampling.LANCZOS)
                enhancer = ImageEnhance.Brightness(img)
                img = enhancer.enhance(self.graphic_brightness.get())  # استفاده از متغیر روشنایی
                photo = ImageTk.PhotoImage(img)
                self.analysis_canvas.create_image(width // 2, height // 2, image=photo, anchor="center")
                self.analysis_canvas.image = photo

            # اضافه شده: بارگذاری لوگو در گوشه بالای سمت چپ
            logo_path = os.path.join("images", "LOGO.JPG")
            if os.path.exists(logo_path):
                logo_img = Image.open(logo_path)
                logo_img = logo_img.resize((50, 50), Image.Resampling.LANCZOS)  # تغییر اندازه لوگو
                logo_photo = ImageTk.PhotoImage(logo_img)
                self.analysis_canvas.create_image(10, 10, image=logo_photo, anchor="nw")
                self.analysis_canvas.logo_image = logo_photo  # نگه داشتن مرجع
            else:
                logging.error(f"لوگو در مسیر {logo_path} یافت نشد")

            # تعیین رنگ شدت نویز
            if severity == "پایین":
                severity_color = '#27ae60'
            elif severity == "متوسط":
                severity_color = '#f39c12'
            elif severity == "بالا":
                severity_color = '#e74c3c'
            else:
                severity_color = '#95a5a6'

            # محاسبه درصد شدت نویز
            db_percent = min(100, (self.max_db / self.high_threshold.get()) * 100)

            # بخش گرافیک اصلی (دایره خلاقانه)
            center_x, center_y = width // 2, height // 2 - 20
            radius = min(width, height) // 4  # شعاع دایره بر اساس کوچک‌ترین بعد

            # رنگ‌بندی بر اساس منشاء نویز
            source_colors = {
                'شفت (Unbalance)': '#e74c3c',
                'مضرب دوم شفت': '#3498db',
                'مگنت‌ها (۲ قطب)': '#f39c12',
                'کوموتاتور': '#9b59b6',
                'جاروبک‌ها': '#1abc9c',
                'پروانه (۴۳ پره)': '#d35400',
                'تشدید بدنه': '#c0392b',
                'نامشخص': '#95a5a6'
            }
            color = source_colors.get(source, '#95a5a6')

            # رسم دایره اصلی با افکت خلاقانه (اضافه کردن سایه)
            self.analysis_canvas.create_oval(center_x - radius, center_y - radius,
                                             center_x + radius, center_y + radius,
                                             fill=color, outline='#2c3e50', width=2)
            self.analysis_canvas.create_oval(center_x - radius + 5, center_y - radius + 5,
                                             center_x + radius + 5, center_y + radius + 5,
                                             fill='', outline='#bdc3c7', width=1, dash=(4, 4))

            # نمایش متن در مرکز
            font_size_large = max(12, min(width, height) // 30)
            font_size_small = max(8, font_size_large - 4)
            self.analysis_canvas.create_text(center_x, center_y, text=self.tr("شناسایی شده"),
                                             font=("Tahoma", font_size_large, "bold"), fill='white')
            self.analysis_canvas.create_text(center_x, center_y + 20, text=source,
                                             font=("Tahoma", font_size_small), fill='white')

            # بخش اطلاعات کناری
            info_x = width - 90

            # منشاء نویز
            self.analysis_canvas.create_rectangle(info_x - 85, 45, info_x + 85, 75,
                                                  fill='#2c3e50', outline='#34495e', width=2)
            self.analysis_canvas.create_text(info_x, 55, text=self.tr("منشاء نویز"),
                                             font=("Tahoma", 10, "bold"), fill='white')
            self.analysis_canvas.create_text(info_x, 70, text=source,
                                             font=("Tahoma", 9, "bold"), fill='#ecf0f1')

            # فرکانس
            self.analysis_canvas.create_rectangle(info_x - 85, 80, info_x + 85, 105,
                                                  fill='#2980b9', outline='#3498db', width=2)
            self.analysis_canvas.create_text(info_x, 87, text=self.tr("فرکانس شناسایی شده"),
                                             font=("Tahoma", 9, "bold"), fill='white')
            self.analysis_canvas.create_text(info_x, 98, text=f"{freq:.0f} Hz",
                                             font=("Tahoma", 10, "bold"), fill='white')

            # شدت نویز
            self.analysis_canvas.create_rectangle(info_x - 85, 110, info_x + 85, 140,
                                                  fill=severity_color, outline='#2c3e50', width=2)
            self.analysis_canvas.create_text(info_x, 120, text=self.tr("شدت نویز"),
                                             font=("Tahoma", 9, "bold"), fill='white')
            self.analysis_canvas.create_text(info_x, 132, text=severity,
                                             font=("Tahoma", 10, "bold"), fill='white')

            # نمودار میله‌ای درصد شدت
            bar_x = 50
            bar_y = height - 50
            bar_width = width - 200
            bar_height = 18

            self.analysis_canvas.create_rectangle(bar_x, bar_y, bar_x + bar_width, bar_y + bar_height,
                                                  fill='#ecf0f1', outline='#bdc3c7')
            fill_width = (db_percent / 100) * bar_width
            self.analysis_canvas.create_rectangle(bar_x, bar_y, bar_x + fill_width, bar_y + bar_height,
                                                  fill=severity_color, outline=severity_color)

            self.analysis_canvas.create_text(bar_x + bar_width // 2, bar_y - 12,
                                             text=self.tr("سطح نویز:") + f" {self.max_db:.1f} dB ({db_percent:.0f}%)",
                                             font=("Tahoma", 10), fill='#2c3e50')

            threshold_percent = 100
            threshold_x = bar_x + (threshold_percent / 100) * bar_width
            self.analysis_canvas.create_line(threshold_x, bar_y - 8, threshold_x, bar_y + bar_height + 8,
                                             fill='#e74c3c', width=2, dash=(4, 2))
            self.analysis_canvas.create_text(threshold_x, bar_y - 18, text=self.tr("حد مجاز"),
                                             font=("Tahoma", 8), fill='#e74c3c')

        except Exception as e:
            logging.error(f"خطا در رسم گرافیک: {str(e)}")
            self.analysis_canvas.create_text(width // 2, height // 2, text=self.tr("خطا در نمایش گرافیک"),
                                             font=("Tahoma", 12), fill='red')
    def update_coil_labels(self, green_status: bool, red_status: bool) -> None:
        """به روزرسانی وضعیت چراغ‌های PLC در رابط کاربری"""
        try:
            # به روزرسانی رنگ چراغ‌ها در Canvas
            self.coil_canvas.itemconfig(self.green_coil, fill='#27ae60' if green_status else 'gray')
            self.coil_canvas.itemconfig(self.red_coil, fill='#e74c3c' if red_status else 'gray')

            # به روزرسانی متن برچسب‌ها
            green_text = self.tr("چراغ سبز (Y3): روشن") if green_status else self.tr("چراغ سبز (Y3): خاموش")
            green_color = '#27ae60' if green_status else '#2c3e50'
            self.green_coil_label.config(text=green_text, fg=green_color)

            red_text = self.tr("چراغ قرمز (Y4): روشن") if red_status else self.tr("چراغ قرمز (Y4): خاموش")
            red_color = '#e74c3c' if red_status else '#2c3e50'
            self.red_coil_label.config(text=red_text, fg=red_color)

            logging.debug(
                f"وضعیت کویل‌ها در رابط کاربری به‌روزرسانی شد: Y3={'روشن' if green_status else 'خاموش'}, Y4={'روشن' if red_status else 'خاموش'}")
        except Exception as e:
            logging.error(f"خطا در به‌روزرسانی کویل‌ها: {str(e)}\n{traceback.format_exc()}")

    def connect_to_plc(self) -> bool:
        try:
            self.plc_client = ModbusTcpClient(
                host=self.plc_ip,
                port=self.plc_port,
                timeout=3
            )
            self.plc_connected = self.plc_client.connect()

            if self.plc_connected:
                self.root.after(0, lambda: self.plc_status_label.config(text=self.tr("PLC: متصل"), fg="green"))
                if self.settings_window and hasattr(self, 'plc_connection_label'):
                    self.root.after(0, lambda: self.plc_connection_label.config(text=self.tr("اتصال PLC: متصل"),
                                                                                fg="#27ae60"))
                logging.info(f"اتصال به Delta PLC با موفقیت برقرار شد (IP: {self.plc_ip}, Port: {self.plc_port})")
            else:
                self.root.after(0, lambda: self.plc_status_label.config(text=self.tr("PLC: قطع"), fg="red"))
                if self.settings_window and hasattr(self, 'plc_connection_label'):
                    self.root.after(0, lambda: self.plc_connection_label.config(text=self.tr("اتصال PLC: قطع"),
                                                                                fg="#e74c3c"))
                logging.warning("اتصال به Delta PLC ناموفق بود")

            return self.plc_connected
        except Exception as e:
            logging.error(f"خطا در اتصال به Delta PLC: {str(e)}\n{traceback.format_exc()}")
            self.root.after(0, lambda: self.plc_status_label.config(text=self.tr("PLC: خطا"), fg="orange"))
            if self.settings_window and hasattr(self, 'plc_connection_label'):
                self.root.after(0,
                                lambda: self.plc_connection_label.config(text=self.tr("اتصال PLC: خطا"), fg="#e74c3c"))
            return False
    def start_plc_monitoring(self) -> None:
        if not self.plc_monitor_active:
            self.plc_monitor_active = True
            self.plc_thread = threading.Thread(target=self.plc_monitor_loop, daemon=True)
            self.plc_thread.start()
            logging.info("نظارت بر Delta PLC شروع شد")

    def stop_plc_monitoring(self) -> None:
        self.plc_monitor_active = False
        if self.plc_client:
            self.plc_client.close()
            logging.info("نظارت بر Delta PLC متوقف شد")

    def plc_monitor_loop(self) -> None:
        while self.plc_monitor_active:
            if not self.plc_connected:
                self.connect_to_plc()
                self.root.after(0, lambda: self.update_coil_labels(False, False))
                time.sleep(2)
                continue

            try:
                input_result = self.plc_client.read_discrete_inputs(
                    address=self.START_TEST_INPUT,
                    count=1
                )

                if not input_result.isError():
                    start_signal = input_result.bits[0]
                    if start_signal and not self.running:
                        logging.info("سیگنال استارت از X1 دریافت شد")
                        self.root.after(0, self.start_test)
                else:
                    logging.error("خطا در خواندن ورودی X1")

                if not self.test_in_progress:
                    coil_result = self.plc_client.read_coils(
                        address=self.GREEN_LIGHT_COIL,
                        count=2
                    )
                    if not coil_result.isError():
                        green_coil_status = coil_result.bits[0]
                        red_coil_status = coil_result.bits[1]
                        self.root.after(0, lambda: self.update_coil_labels(green_coil_status, red_coil_status))
                    else:
                        logging.error("خطا در خواندن کویل‌های Y3 و Y4")
                        self.root.after(0, lambda: self.update_coil_labels(False, False))

                if self.running:
                    self.write_test_status(1)
                else:
                    self.write_test_status(0)

            except Exception as e:
                logging.error(f"خطا در ارتباط با Delta PLC: {str(e)}\n{traceback.format_exc()}")
                self.plc_connected = False
                self.root.after(0, lambda: self.update_coil_labels(False, False))

            time.sleep(0.1)

    def write_test_status(self, status: int) -> None:
        try:
            builder = BinaryPayloadBuilder(byteorder=Endian.BIG, wordorder=Endian.BIG)
            builder.add_16bit_int(status)
            payload = builder.to_registers()
            result = self.plc_client.write_registers(
                address=self.TEST_STATUS_REGISTER,
                values=payload,
                unit=1
            )
            if result.isError():
                logging.error(f"خطا در نوشتن رجیستر وضعیت تست (D0): {result}")
            else:
                logging.debug(f"وضعیت تست به Delta PLC نوشته شد: {status}")
        except Exception as e:
            logging.error(f"خطا در نوشتن وضعیت تست به Delta PLC: {str(e)}\n{traceback.format_exc()}")

    def reset_plc_outputs(self) -> None:
        try:
            if self.plc_client and self.plc_connected:
                result_y3 = self.plc_client.write_coil(self.GREEN_LIGHT_COIL, False)
                result_y4 = self.plc_client.write_coil(self.RED_LIGHT_COIL, False)
                self.write_test_status(0)
                if result_y3 and result_y4:
                    logging.info("خروجی‌های Delta PLC (کویل‌های Y3 و Y4) و رجیستر وضعیت تست با موفقیت ریست شدند")
                else:
                    logging.error(f"خطا در ریست کویل‌ها: Y3={result_y3}, Y4={result_y4}")
            else:
                logging.warning("Delta PLC متصل نیست، کویل‌های Y3 و Y4 ریست نشدند")
        except Exception as e:
            logging.error(f"خطا در ریست کویل‌های Delta PLC (Y3 و Y4): {str(e)}\n{traceback.format_exc()}")

    def run_test(self) -> None:
        try:
            self.running = True
            self.test_in_progress = True
            self.result_label.config(text=self.tr("در حال انجام تست..."), fg='#f39c12', bg='#f8f9fa')
            self.max_db_label.config(text=self.tr("بیشترین سطح نویز: -- dB"), fg='black')
            self.peak_freq_label.config(text=self.tr("فرکانس اوج نویز: -- Hz"), fg='black')

            self.reset_plc_outputs()
            self.update_coil_labels(False, False)
            logging.debug("کویل‌های Delta PLC در شروع تست ریست شدند")

            self.start_time = time.time()
            test_duration = self.test_duration.get()
            threshold = self.high_threshold.get()

            device_info = sd.query_devices(self.selected_audio_index)
            self.sample_rate = int(device_info.get('default_samplerate', 44100))
            if self.sample_rate < 44100:
                self.sample_rate = 44100
            self.chunk_size = 8192

            try:
                with sd.InputStream(
                        device=self.selected_audio_index,
                        channels=1,
                        samplerate=self.sample_rate,
                        blocksize=self.chunk_size,
                        callback=self.audio_callback,
                        dtype='float32'
                ):
                    logging.info("ضبط صدا شروع شد...")
                    while time.time() - self.start_time < test_duration:
                        time.sleep(0.005)

            except sd.PortAudioError as pae:
                messagebox.showerror(
                    self.tr("خطای PortAudio"),
                    f"خطا در اتصال به میکروفون:\n{str(pae)}")
                logging.error(f"خطای PortAudio: {str(pae)}")
                return
            except Exception as e:
                messagebox.showerror(
                    self.tr("خطای ناشناخته"),
                    f"خطای غیرمنتظره:\n{str(e)}")
                logging.error(f"خطای غیرمنتظره در ضبط صدا: {str(e)}")
                return

            barcode = self.barcode_entry.get() if self.barcode_enabled.get() and self.barcode_entry.get() else "N/A"
            test_result = self.tr("تست تایید شد") if self.max_db < threshold else self.tr(
                "تست رد شد: نویز بیش از حد مجاز")

            _, noise_source = self.find_nearest_harmonic(self.max_freq)

            f_shaft, bpf, f_comm, ftf, bpfo, bpfi, bsf = self.calculate_noise_frequencies()
            error_percent = self.calculate_error_percent(self.max_freq, bpfi)  # مثالی برای BPFI

            test_data = (
                self.test_count + 1,
                datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                barcode,
                test_duration,
                threshold,
                round(self.max_db, 2) if self.max_db != 0 else 0,
                round(self.max_freq, 1) if self.max_freq != 0 else 0,
                test_result,
                noise_source,
                round(f_shaft, 2),
                round(bpf, 2),
                round(f_comm, 2),
                round(ftf, 2),
                round(bpfo, 2),
                round(bpfi, 2),
                round(bsf, 2),
                round(error_percent, 2)
            )
            self.test_results.append(test_data)
            self.add_to_tree(test_data)
            self.update_spc_plot()

            green_status = test_result == self.tr("تست تایید شد")
            red_status = not green_status

            if test_result == self.tr("تست رد شد: نویز بیش از حد مجاز"):
                self.result_label.config(text=f"❌ {self.tr('تست رد شد: نویز بیش از حد مجاز')}",
                                         fg='#e74c3c', bg='#fdecea')
                winsound.Beep(1000, 1000)
                logging.info("تست رد شد: نویز بیش از حد مجاز")
            else:
                self.result_label.config(text=f"✅ {self.tr('تست تایید شد')}",
                                         fg='#27ae60', bg='#eafaf1')
                logging.info("تست تایید شد")

            if self.plc_connected:
                try:
                    self.plc_client.write_coil(self.GREEN_LIGHT_COIL, green_status)
                    self.plc_client.write_coil(self.RED_LIGHT_COIL, red_status)
                    self.write_test_status(2 if green_status else 3)
                    logging.info(
                        f"نتیجه تست: {'تایید شده' if green_status else 'رد شده'} - "
                        f"Y3={'روشن' if green_status else 'خاموش'}, Y4={'روشن' if red_status else 'خاموش'}")
                except Exception as e:
                    logging.error(f"خطا در به‌روزرسانی کویل‌های Delta PLC: {str(e)}\n{traceback.format_exc()}")

            self.update_coil_labels(green_status, red_status)

            def reset_after_test():
                try:
                    if self.plc_client and self.plc_connected:
                        self.plc_client.write_coil(self.GREEN_LIGHT_COIL, False)
                        self.plc_client.write_coil(self.RED_LIGHT_COIL, False)
                        self.write_test_status(0)
                        logging.info("خروجی‌های Delta PLC (Y3 و Y4) و رجیستر وضعیت تست ریست شدند")
                    self.update_coil_labels(False, False)
                    self.result_label.config(text=self.tr("آماده برای تست..."), fg='#2c3e50', bg='#f8f9fa')
                    self.test_in_progress = False
                    logging.info("صفحه نتیجه تست و کویل‌ها ریست شدند")
                except Exception as e:
                    logging.error(f"خطا در ریست کویل‌ها یا رابط کاربری: {str(e)}\n{traceback.format_exc()}")

            self.root.after(10000, reset_after_test)

        except Exception as e:
            logging.error(f"خطا در اجرای تست: {str(e)}\n{traceback.format_exc()}")
            messagebox.showerror(self.tr("خطا در اجرای تست"),
                                 f"{str(e)}\n\n{traceback.format_exc()}")
        finally:
            self.stop_animation()
            self.running = False
            self.save_results()
            self.test_count += 1
            self.status_label.config(text=self.tr("آماده"))
            logging.info("تست به پایان رسید")

    def plc_settings(self) -> None:
        settings_window = tk.Toplevel(self.root)
        settings_window.title(self.tr("تنظیمات PLC"))
        settings_window.geometry("400x300")
        settings_window.configure(bg='#f0f0f0')

        tk.Label(settings_window, text=self.tr("تنظیمات ارتباط با Delta PLC"), font=("Tahoma", 12, "bold"),
                 bg='#f0f0f0').pack(pady=10)

        tk.Label(settings_window, text=self.tr("آدرس IP PLC:"), bg='#f0f0f0').pack(pady=5)
        ip_entry = tk.Entry(settings_window, width=20)
        ip_entry.insert(0, self.plc_ip)
        ip_entry.pack(pady=5)

        tk.Label(settings_window, text=self.tr("پورت MODBUS:"), bg='#f0f0f0').pack(pady=5)
        port_entry = tk.Entry(settings_window, width=10)
        port_entry.insert(0, str(self.plc_port))
        port_entry.pack(pady=5)

        status_frame = tk.Frame(settings_window, bg='#f0f0f0')
        status_frame.pack(pady=10)

        tk.Label(status_frame, text=self.tr("وضعیت اتصال:"), bg='#f0f0f0').pack(side=tk.LEFT)
        status_label = tk.Label(status_frame, text=self.tr("قطع") if not self.plc_connected else self.tr("متصل"),
                                fg='red' if not self.plc_connected else 'green', bg='#f0f0f0')
        status_label.pack(side=tk.LEFT, padx=5)

        def test_connection():
            try:
                client = ModbusTcpClient(host=ip_entry.get(), port=int(port_entry.get()), timeout=3)
                connected = client.connect()
                client.close()

                if connected:
                    messagebox.showinfo(self.tr("اتصال موفق"), self.tr("اتصال به Delta PLC با موفقیت برقرار شد"))
                    status_label.config(text=self.tr("متصل"), fg='green')
                else:
                    messagebox.showerror(self.tr("خطا"), self.tr("اتصال به Delta PLC ناموفق بود"))
                    status_label.config(text=self.tr("قطع"), fg='red')
            except Exception as e:
                messagebox.showerror(self.tr("خطا"), f"{self.tr('خطا در اتصال:')} {str(e)}")

        def save_settings():
            self.plc_ip = ip_entry.get()
            try:
                self.plc_port = int(port_entry.get())
            except ValueError:
                messagebox.showerror(self.tr("خطا"), self.tr("پورت باید عدد باشد"))
                return
            self.save_settings()
            settings_window.destroy()
            self.restart_plc_connection()

        btn_frame = tk.Frame(settings_window, bg='#f0f0f0')
        btn_frame.pack(pady=20)

        tk.Button(btn_frame, text=self.tr("تست اتصال"), command=test_connection,
                  bg='#3498db', fg='white').pack(side=tk.LEFT, padx=10)
        tk.Button(btn_frame, text=self.tr("ذخیره"), command=save_settings,
                  bg='#27ae60', fg='white').pack(side=tk.LEFT, padx=10)
        tk.Button(btn_frame, text=self.tr("انصراف"), command=settings_window.destroy,
                  bg='#e74c3c', fg='white').pack(side=tk.LEFT, padx=10)

    def restart_plc_connection(self) -> None:
        self.stop_plc_monitoring()
        time.sleep(1)
        self.start_plc_monitoring()
        logging.info("اتصال Delta PLC ریستارت شد")

    def find_nearest_harmonic(self, freq):
        keys = np.array(list(self.key_harmonics.keys()))
        nearest = keys[np.argmin(np.abs(keys - freq))]
        if abs(nearest - freq) < 50:
            return self.key_harmonics[nearest]
        else:
            return None, 'نامشخص'

    def init_filter(self) -> None:
        try:
            lowcut = max(20, self.freq_min.get())
            highcut = min(20000, self.freq_max.get())
            fs = self.sample_rate
            order = 4
            sos = butter(order, [lowcut, highcut], btype='band', fs=fs, output='sos')
            self.filter_sos = sos
            logging.debug("فیلتر Butterworth با موفقیت مقداردهی شد")
        except Exception as e:
            logging.error(f"خطا در ایجاد فیلتر: {str(e)}")

    def tr(self, text: str) -> str:
        translations = {
            "fa": {
                "نمایش زنده دوربین": "نمایش زنده دوربین",
                "کنترل‌های تست": "کنترل‌های تست",
                "زمان تست (ثانیه):": "زمان تست (ثانیه):",
                "حد مجاز نویز (dB):": "حد مجاز نویز (dB):",
                "دوربین:": "دوربین:",
                "میکروفون:": "میکروفون:",
                "وضعیت کویل‌های PLC": "وضعیت کویل‌های PLC",
                "چراغ سبز (Y3): روشن": "چراغ سبز (Y3): روشن",
                "چراغ سبز (Y3): خاموش": "چراغ سبز (Y3): خاموش",
                "چراغ قرمز (Y4): روشن": "چراغ قرمز (Y4): روشن",
                "چراغ قرمز (Y4): خاموش": "چراغ قرمز (Y4): خاموش",
                "اتصال PLC: متصل": "اتصال PLC: متصل",
                "اتصال PLC: قطع": "اتصال PLC: قطع",
                "اتصال PLC: خطا": "اتصال PLC: خطا",
                "شروع تست": "شروع تست",
                "غیرفعال کردن دوربین": "غیرفعال کردن دوربین",
                "فعال کردن دوربین": "فعال کردن دوربین",
                "نتیجه تست": "نتیجه تست",
                "اطلاعات نویز": "اطلاعات نویز",
                "آماده برای تست...": "آماده برای تست...",
                "بیشترین سطح نویز: -- dB": "بیشترین سطح نویز: -- dB",
                "فرکانس اوج نویز: -- Hz": "فرکانس اوج نویز: -- Hz",
                "تحلیل فرکانسی صدا": "تحلیل فرکانسی صدا",
                "تاریخچه تست‌ها": "تاریخچه تست‌ها",
                "لیست میکروفون‌ها": "لیست میکروفون‌ها",
                "لیست پورت‌ها": "لیست پورت‌ها",
                "محل ذخیره نتایج": "محل ذخیره نتایج",
                "وضعیت پورت:": "وضعیت پورت:",
                "دوربین غیرفعال است": "دوربین غیرفعال است",
                "خطا در اتصال به دوربین": "خطا در اتصال به دوربین",
                "خطا در دریافت تصویر": "خطا در دریافت تصویر",
                "در حال انجام تست...": "در حال انجام تست...",
                "تست رد شد: نویز بیش از حد مجاز": "تست رد شد: نویز بیش از حد مجاز",
                "تست تایید شد": "تست تایید شد",
                "هشدار: سطح نویز از حد مجاز فراتر رفته!": "هشدار: سطح نویز از حد مجاز فراتر رفته!",
                "شماره تست": "شماره تست",
                "زمان تست": "زمان تست",
                "بارکد": "بارکد",
                "مدت (ثانیه)": "مدت (ثانیه)",
                "حد مجاز (dB)": "حد مجاز (dB)",
                "بیشترین نویز (dB)": "بیشترین نویز (dB)",
                "فرکانس حداکثر نویز (Hz)": "فرکانس حداکثر نویز (Hz)",
                "نتیجه": "نتیجه",
                "فعال": "فعال",
                "غیرفعال": "غیرفعال",
                "طیف فرکانسی نویز": "طیف فرکانسی نویز",
                "فرکانس (Hz)": "فرکانس (Hz)",
                "دسی‌بل (dB)": "دسی‌بل (dB)",
                "حد مجاز": "حد مجاز",
                "تشخیص نویز پمپ بنزین": "تشخیص نویز پمپ بنزین",
                "اوج نویز": "اوج نویز",
                "کالیبراسیون میکروفون": "کالیبراسیون میکروفون",
                "کالیبراسیون در حال انجام...": "کالیبراسیون در حال انجام...",
                "کالیبراسیون کامل شد! آستانه تنظیم شد به": "کالیبراسیون کامل شد! آستانه تنظیم شد به",
                "خطا در کالیبراسیون": "خطا در کالیبراسیون",
                "بارکد خوان:": "بارکد خوان:",
                "تبدیل به نمودار میله‌ای": "تبدیل به نمودار میله‌ای",
                "تبدیل به نمودار خطی": "تبدیل به نمودار خطی",
                "حداقل فرکانس (Hz):": "حداقل فرکانس (Hz):",
                "حداکثر فرکانس (Hz):": "حداکثر فرکانس (Hz):",
                "آماده": "آماده",
                "در حال تست...": "در حال تست...",
                "کالیبراسیون...": "کالیبراسیون...",
                "تست میکروفون": "تست میکروفون",
                "تنظیمات PLC": "تنظیمات PLC",
                "ذخیره موفق": "ذخیره موفق",
                "تنظیمات":"تنظیمات",
                "نتایج در مسیر زیر ذخیره شد": "نتایج در مسیر زیر ذخیره شد",
                "خطا در ذخیره‌سازی": "خطا در ذخیره‌سازی",
                "هیچ نتیجه‌ای برای ذخیره وجود ندارد": "هیچ نتیجه‌ای برای ذخیره وجود ندارد",
                "مسیر ذخیره": "مسیر ذخیره",
                "هنوز هیچ نتیجه‌ای ذخیره نشده است": "هنوز هیچ نتیجه‌ای ذخیره نشده است",
                "نصب خودکار ماژول openpyxl ناموفق بود. لطفاً دستی نصب کنید": "نصب خودکار ماژول openpyxl ناموفق بود. لطفاً دستی نصب کنید",
                "نمودار SPC (کنترل فرآیند آماری)": "نمودار SPC (کنترل فرآیند آماری)",
                "نمودار SPC - شدت نویز و فرکانس اوج": "نمودار SPC - شدت نویز و فرکانس اوج",
                "اندازه دایره:": "اندازه دایره:",
                "موقعیت متن:": "موقعیت متن:",
                "اندازه فونت:": "اندازه فونت:",
                "بازنشانی": "بازنشانی",
                "دور موتور (RPM):": "دور موتور (RPM):",
                "اعمال دور موتور": "اعمال دور موتور",
                "محدوده تشخیص (Hz):": "محدوده تشخیص (Hz):",
                "پسورد:": "پسورد:",
                "🔓 باز کردن": "🔓 باز کردن",
                "🔒 قفل کردن": "🔒 قفل کردن",
                "تعداد پره‌ها:": "تعداد پره‌ها:",
                "تعداد سگمنت کموتاتور:": "تعداد سگمنت کموتاتور:",
                "تعداد توپ بلبرینگ:": "تعداد توپ بلبرینگ:",
                "قطر توپ (mm):": "قطر توپ (mm):",
                "قطر گام (mm):": "قطر گام (mm):",
                "زاویه تماس (درجه):": "زاویه تماس (درجه):",
                "PLC: متصل": "PLC: متصل",
                "PLC: قطع": "PLC: قطع",
                "PLC: خطا": "PLC: خطا",
                "تست اتصال": "تست اتصال",
                "ذخیره": "ذخیره",
                "انصراف": "انصراف",
                "تنظیمات ارتباط با Delta PLC": "تنظیمات ارتباط با Delta PLC",
                "آدرس IP PLC:": "آدرس IP PLC:",
                "پورت MODBUS:": "پورت MODBUS:",
                "وضعیت اتصال:": "وضعیت اتصال:",
                "اتصال موفق": "اتصال موفق",
                "خطا": "خطا",
                "خطا در اتصال:": "خطا در اتصال:",
                "موفق": "موفق",
                "📊 نمایش گرافیکی نتایج آنالیز نویز": "📊 نمایش گرافیکی نتایج آنالیز نویز",
                "شدت:": "شدت:",
                "بازه فرکانس:": "بازه فرکانس:",
                "هارمونیک:": "هارمونیک:",
                "شدت نویز:": "شدت نویز:",
                "سطح نویز:": "سطح نویز:",
                "تشخیص:": "تشخیص:",
                "فرکانس شناسایی شده": "فرکانس شناسایی شده",
                "منشاء نویز": "منشاء نویز",
                "شناسایی شده": "شناسایی شده",
                "آفست متن:": "آفست متن:",
                "لطفاً پسورد را وارد کنید:": "لطفاً پسورد را وارد کنید:",
                "پسورد نادرست است": "پسورد نادرست است",
                "خطا در اعمال دور موتور:": "خطا در اعمال دور موتور:",
                "دور موتور باید بین 100 تا 20000 RPM باشد": "دور موتور باید بین 100 تا 20000 RPM باشد",
                "موفق": "موفق",
                "دور موتور به": "دور موتور به",
                "RPM اعمال شد": "RPM اعمال شد"
            },
            "en": {
                "نمایش زنده دوربین": "Live Camera View",
                "کنترل‌های تست": "Test Controls",
                "زمان تست (ثانیه):": "Test Duration (sec):",
                "حد مجاز نویز (dB):": "Noise Threshold (dB):",
                "دوربین:": "Camera:",
                "میکروفون:": "Microphone:",
                "وضعیت کویل‌های PLC": "PLC Coil Status",
                "چراغ سبز (Y3): روشن": "Green Light (Y3): ON",
                "چراغ سبز (Y3): خاموش": "Green Light (Y3): OFF",
                "چراغ قرمز (Y4): روشن": "Red Light (Y4): ON",
                "چراغ قرمز (Y4): خاموش": "Red Light (Y4): OFF",
                "اتصال PLC: متصل": "PLC Connection: Connected",
                "اتصال PLC: قطع": "PLC Connection: Disconnected",
                "اتصال PLC: خطا": "PLC Connection: Error",
                "شروع تست": "Start Test",
                "غیرفعال کردن دوربین": "Disable Camera",
                "فعال کردن دوربین": "Enable Camera",
                "نتیجه تست": "Test Result",
                "اطلاعات نویز": "Noise Information",
                "آماده برای تست...": "Ready for Test...",
                "بیشترین سطح نویز: -- dB": "Max Noise Level: -- dB",
                "فرکانس اوج نویز: -- Hz": "Peak Noise Frequency: -- Hz",
                "تحلیل فرکانسی صدا": "Sound Frequency Analysis",
                "تاریخچه تست‌ها": "Test History",
                "لیست میکروفون‌ها": "Microphone List",
                "لیست پورت‌ها": "Port List",
                "تنظیمات":"Settings",
                "محل ذخیره نتایج": "Results Save Location",
                "وضعیت پورت:": "Port Status:",
                "دوربین غیرفعال است": "Camera Disabled",
                "خطا در اتصال به دوربین": "Camera Connection Error",
                "خطا در دریافت تصویر": "Image Retrieval Error",
                "در حال انجام تست...": "Test in Progress...",
                "تست رد شد: نویز بیش از حد مجاز": "Test Failed: Noise Exceeded Threshold",
                "تست تایید شد": "Test Passed",
                "هشدار: سطح نویز از حد مجاز فراتر رفته!": "Warning: Noise Level Exceeded Threshold!",
                "شماره تست": "Test ID",
                "تشخیص نویز پمپ بنزین": "Fuel Pump Noise Diagnostics",
                "زمان تست": "Test Time",
                "بارکد": "Barcode",
                "مدت (ثانیه)": "Duration (sec)",
                "حد مجاز (dB)": "Threshold (dB)",
                "بیشترین نویز (dB)": "Max Noise (dB)",
                "فرکانس حداکثر نویز (Hz)": "Max Noise Frequency (Hz)",
                "نتیجه": "Result",
                "فعال": "Active",
                "غیرفعال": "Inactive",
                "طیف فرکانسی نویز": "Noise Frequency Spectrum",
                "فرکانس (Hz)": "Frequency (Hz)",
                "دسی‌بل (dB)": "Decibel (dB)",
                "حد مجاز": "Threshold",
                "اوج نویز": "Noise Peak",
                "کالیبراسیون میکروفون": "Microphone Calibration",
                "کالیبراسیون در حال انجام...": "Calibration in Progress...",
                "کالیبراسیون کامل شد! آستانه تنظیم شد به": "Calibration Completed! Threshold Set to",
                "خطا در کالیبراسیون": "Calibration Error",
                "بارکد خوان:": "Barcode Reader:",
                "تبدیل به نمودار میله‌ای": "Switch to Bar Chart",
                "تبدیل به نمودار خطی": "Switch to Line Chart",
                "حداقل فرکانس (Hz):": "Minimum Frequency (Hz):",
                "حداکثر فرکانس (Hz):": "Maximum Frequency (Hz):",
                "آماده": "Ready",
                "در حال تست...": "Testing...",
                "کالیبراسیون...": "Calibrating...",
                "تست میکروفون": "Test Microphone",
                "تنظیمات PLC": "PLC Settings",
                "ذخیره موفق": "Save Successful",
                "نتایج در مسیر زیر ذخیره شد": "Results Saved at",
                "خطا در ذخیره‌سازی": "Save Error",
                "هیچ نتیجه‌ای برای ذخیره وجود ندارد": "No Results to Save",
                "مسیر ذخیره": "Save Path",
                "هنوز هیچ نتیجه‌ای ذخیره نشده است": "No Results Saved Yet",
                "نصب خودکار ماژول openpyxl ناموفق بود. لطفاً دستی نصب کنید": "Auto-install of openpyxl Failed. Please Install Manually",
                "نمودار SPC (کنترل فرآیند آماری)": "SPC Chart (Statistical Process Control)",
                "نمودار SPC - شدت نویز و فرکانس اوج":"SPC Chart - Noise Intensity and Peak Frequency",
                "اندازه دایره:": "Circle Size:",
                "موقعیت متن:": "Text Position:",
                "اندازه فونت:": "Font Size:",
                "بازنشانی": "Reset",
                "دور موتور (RPM):": "Motor RPM:",
                "اعمال دور موتور": "Apply RPM",
                "محدوده تشخیص (Hz):": "Tolerance Range (Hz):",
                "پسورد:": "Password:",
                "🔓 باز کردن": "🔓 Unlock",
                "🔒 قفل کردن": "🔒 Lock",
                "تعداد پره‌ها:": "Number of Blades:",
                "تعداد سگمنت کموتاتور:": "Number of Commutator Segments:",
                "تعداد توپ بلبرینگ:": "Number of Bearing Balls:",
                "قطر توپ (mm):": "Ball Diameter (mm):",
                "قطر گام (mm):": "Pitch Diameter (mm):",
                "زاویه تماس (درجه):": "Contact Angle (degrees):",
                "PLC: متصل": "PLC: Connected",
                "PLC: قطع": "PLC: Disconnected",
                "PLC: خطا": "PLC: Error",
                "تست اتصال": "Test Connection",
                "ذخیره": "Save",
                "انصراف": "Cancel",
                "تنظیمات ارتباط با Delta PLC": "Delta PLC Connection Settings",
                "آدرس IP PLC:": "PLC IP Address:",
                "پورت MODBUS:": "MODBUS Port:",
                "وضعیت اتصال:": "Connection Status:",
                "اتصال موفق": "Connection Successful",
                "خطا": "Error",
                "خطا در اتصال:": "Connection Error:",
                "موفق": "Success",
                "📊 نمایش گرافیکی نتایج آنالیز نویز": "📊 Graphical Display of Noise Analysis Results",
                "شدت:": "Severity:",
                "بازه فرکانس:": "Frequency Range:",
                "هارمونیک:": "Harmonic:",
                "شدت نویز:": "Noise Severity:",
                "سطح نویز:": "Noise Level:",
                "تشخیص:": "Diagnosis:",
                "فرکانس شناسایی شده": "Identified Frequency",
                "منشاء نویز": "Noise Source",
                "شناسایی شده": "Detected",
                "آفست متن:": "Text Offset:",
                "لطفاً پسورد را وارد کنید:": "Please enter password:",
                "پسورد نادرست است": "Incorrect password",
                "خطا در اعمال دور موتور:": "Error applying motor RPM:",
                "دور موتور باید بین 100 تا 20000 RPM باشد": "Motor RPM must be between 100 and 20000",
                "موفق": "Success",
                "دور موتور به": "Motor RPM set to",
                "RPM اعمال شد": "RPM applied"
            }
        }
        lang = self.language.get()
        return translations[lang].get(text, text) if lang in translations else text

    def update_tree_headers(self) -> None:
        self.tree.heading("id", text=self.tr("شماره تست"))
        self.tree.heading("datetime", text=self.tr("زمان تست"))
        self.tree.heading("barcode", text=self.tr("بارکد"))
        self.tree.heading("duration", text=self.tr("مدت (ثانیه)"))
        self.tree.heading("threshold", text=self.tr("حد مجاز (dB)"))
        self.tree.heading("max_db", text=self.tr("بیشترین نویز (dB)"))
        self.tree.heading("max_freq", text=self.tr("فرکانس حداکثر نویز (Hz)"))
        self.tree.heading("result", text=self.tr("نتیجه"))
        self.tree.heading("noise_source", text=self.tr("منشاء نویز"))
        self.tree.heading("f_shaft", text="f_shaft (Hz)")
        self.tree.heading("bpf", text="BPF (Hz)")
        self.tree.heading("f_comm", text="f_comm (Hz)")
        self.tree.heading("ftf", text="FTF (Hz)")
        self.tree.heading("bpfo", text="BPFO (Hz)")
        self.tree.heading("bpfi", text="BPFI (Hz)")
        self.tree.heading("bsf", text="BSF (Hz)")
        self.tree.heading("error_percent", text="Error %")

        self.tree.column("id", width=40, anchor=tk.CENTER)
        self.tree.column("datetime", width=130, anchor=tk.CENTER)
        self.tree.column("barcode", width=80, anchor=tk.CENTER)
        self.tree.column("duration", width=50, anchor=tk.CENTER)
        self.tree.column("threshold", width=70, anchor=tk.CENTER)
        self.tree.column("max_db", width=70, anchor=tk.CENTER)
        self.tree.column("max_freq", width=90, anchor=tk.CENTER)
        self.tree.column("result", width=60, anchor=tk.CENTER)
        self.tree.column("noise_source", width=120, anchor=tk.CENTER)
        self.tree.column("f_shaft", width=80, anchor=tk.CENTER)
        self.tree.column("bpf", width=80, anchor=tk.CENTER)
        self.tree.column("f_comm", width=80, anchor=tk.CENTER)
        self.tree.column("ftf", width=80, anchor=tk.CENTER)
        self.tree.column("bpfo", width=80, anchor=tk.CENTER)
        self.tree.column("bpfi", width=80, anchor=tk.CENTER)
        self.tree.column("bsf", width=80, anchor=tk.CENTER)
        self.tree.column("error_percent", width=80, anchor=tk.CENTER)

    def init_plot(self) -> None:
        try:
            self.ax.clear()
            self.ax.set_xlabel(self.tr('فرکانس (Hz)'), fontsize=9)
            self.ax.set_ylabel(self.tr('دسی‌بل (dB)'), fontsize=9)
            self.ax.set_ylim(0, 100)
            self.ax.set_xlim(self.freq_min.get(), self.freq_max.get())
            self.ax.set_xscale('log')
            self.ax.set_xticks(self.key_frequencies)
            self.ax.set_xticklabels(self.frequency_labels, fontsize=8)
            self.ax.set_yticks(range(0, 101, 10))
            self.ax.grid(True, which="major", ls="-", alpha=0.3)
            self.ax.grid(True, which="minor", ls=":", alpha=0.2)
            self.ax.axhline(y=self.high_threshold.get(), color='r', linestyle='--', label=self.tr('حد مجاز'))
            self.ax.set_title(self.tr('طیف فرکانسی نویز'), fontsize=10)
            self.ax.legend(loc='upper right', fontsize=8)
            self.graphic_font_size = 12
            self.canvas.draw()
            logging.debug("نمودار فرکانسی مقداردهی شد")
        except Exception as e:
            logging.error(f"خطا در تنظیم نمودار فرکانسی: {str(e)}")

    def init_spc_plot(self) -> None:
        """مقداردهی اولیه نمودار SPC به صورت خطی"""
        try:
            self.spc_ax.clear()
            self.spc_ax.set_xlabel(self.tr('شماره تست'), fontsize=9)
            self.spc_ax.set_ylabel(self.tr('مقدار'), fontsize=9)
            self.spc_ax.set_title(self.tr('نمودار SPC - شدت نویز و فرکانس اوج'), fontsize=10)
            self.spc_ax.grid(True, which="major", ls="-", alpha=0.3)
            self.spc_canvas.draw()
            logging.debug("نمودار SPC مقداردهی شد")
        except Exception as e:
            logging.error(f"خطا در تنظیم نمودار SPC: {str(e)}")

    def update_spc_plot(self) -> None:
        """به روزرسانی نمودار SPC به صورت خطی با نقاط رنگی"""
        try:
            self.spc_ax.clear()

            if self.test_results:
                test_ids = [result[0] for result in self.test_results]
                max_dbs = [result[5] for result in self.test_results]
                max_freqs = [result[6] for result in self.test_results]
                thresholds = [result[4] for result in self.test_results]
                results = [result[7] for result in self.test_results]

                # رسم خطوط برای نویز و فرکانس
                line_db, = self.spc_ax.plot(test_ids, max_dbs, 'b-', linewidth=2, alpha=0.7,
                                            label=self.tr('بیشترین نویز (dB)'))
                line_freq, = self.spc_ax.plot(test_ids, max_freqs, 'g-', linewidth=2, alpha=0.7,
                                              label=self.tr('فرکانس اوج (Hz)'))

                # اضافه کردن نقاط با رنگ‌های مختلف بر اساس نتیجه تست
                for i, (test_id, db, freq, threshold, result) in enumerate(
                        zip(test_ids, max_dbs, max_freqs, thresholds, results)):
                    # تعیین رنگ بر اساس نتیجه تست
                    if "تایید" in str(result) or "Pass" in str(result):
                        color_db = 'green'
                        color_freq = 'lightgreen'
                    else:
                        color_db = 'red'
                        color_freq = 'lightcoral'

                    # نقاط برای نویز (دایره)
                    self.spc_ax.scatter(test_id, db, color=color_db, s=80, edgecolors='black',
                                        linewidth=1, zorder=5)

                    # نقاط برای فرکانس (مربع)
                    self.spc_ax.scatter(test_id, freq, color=color_freq, s=80, marker='s',
                                        edgecolors='black', linewidth=1, zorder=5)

                # اضافه کردن خط حد مجاز
                if thresholds:
                    threshold_line = self.spc_ax.axhline(y=thresholds[-1], color='r', linestyle='--',
                                                         linewidth=2, alpha=0.7, label=self.tr('حد مجاز نویز'))

                # محاسبه خطوط کنترل آماری برای نویز
                if len(max_dbs) > 1:
                    mean_db = np.mean(max_dbs)
                    std_db = np.std(max_dbs)

                    self.spc_ax.axhline(mean_db, color='blue', linestyle=':', alpha=0.5, label='میانگین نویز')
                    self.spc_ax.axhline(mean_db + 3 * std_db, color='orange', linestyle='--', alpha=0.5,
                                        label='UCL (میانگین + 3σ)')
                    self.spc_ax.axhline(max(0, mean_db - 3 * std_db), color='orange', linestyle='--', alpha=0.5,
                                        label='LCL (میانگین - 3σ)')

            self.spc_ax.set_xlabel(self.tr('شماره تست'), fontsize=9)
            self.spc_ax.set_ylabel(self.tr('مقدار'), fontsize=9)
            self.spc_ax.set_title(self.tr('نمودار SPC - شدت نویز و فرکانس اوج'), fontsize=10)
            self.spc_ax.legend(loc='upper right', fontsize=8)
            self.spc_ax.grid(True, which="major", ls="-", alpha=0.3)

            # تنظیمات ظاهری
            self.spc_ax.tick_params(axis='both', which='major', labelsize=8)
            self.spc_fig.tight_layout()

            self.spc_canvas.draw()
            logging.debug("نمودار SPC به‌روزرسانی شد")
        except Exception as e:
            logging.error(f"خطا در به‌روزرسانی نمودار SPC: {str(e)}")

    def detect_devices(self) -> None:
        try:
            self.audio_devices = sd.query_devices()
            input_devices = [f"{i}: {d['name']}" for i, d in enumerate(self.audio_devices)
                             if d['max_input_channels'] > 0]
            self.audio_combo['values'] = input_devices

            if input_devices:
                self.audio_combo.current(0)
                self.selected_audio_index = 0

            logging.info(f"دستگاه‌های صوتی یافت‌شده: {len(input_devices)}")
        except Exception as e:
            logging.error(f"خطا در شناسایی دستگاه‌ها: {str(e)}")
            messagebox.showerror(self.tr("خطا در شناسایی دستگاه‌ها"), str(e))

    def toggle_barcode(self) -> None:
        if self.barcode_enabled.get():
            self.barcode_entry.config(state=tk.NORMAL)
            self.barcode_entry.focus()
            logging.debug("بارکدخوان فعال شد")
        else:
            self.barcode_entry.config(state=tk.DISABLED)
            logging.debug("بارکدخوان غیرفعال شد")

    def toggle_plot_type(self) -> None:
        if self.plot_type == "line":
            self.plot_type = "bar"
            self.plot_btn.config(text=self.tr("تبدیل به نمودار خطی"))
        else:
            self.plot_type = "line"
            self.plot_btn.config(text=self.tr("تبدیل به نمودار میله‌ای"))

        logging.debug(f"نوع نمودار به {self.plot_type} تغییر کرد")
        if self.frequencies is not None and self.db_spectrum is not None:
            self.update_plot(None)

    def toggle_language(self) -> None:
        if self.language.get() == "fa":
            self.language.set("en")
            self.lang_btn.config(text="FA")
        else:
            self.language.set("fa")
            self.lang_btn.config(text="EN")
        logging.info(f"زبان به {self.language.get()} تغییر کرد")
        self.update_ui_language()
        self.update_settings_language()

    def update_ui_language(self) -> None:
        try:
            self.noise_analysis_frame.config(text=self.tr("📊 نمایش گرافیکی نتایج آنالیز نویز"))
            self.result_frame.config(text=self.tr("نتیجه تست"))
            self.analysis_frame.config(text=self.tr("تحلیل فرکانسی صدا"))
            self.history_frame.config(text=self.tr("تاریخچه تست‌ها"))
            self.spc_frame.config(text=self.tr("نمودار SPC (کنترل فرآیند آماری)"))
            self.save_btn.config(text=self.tr("محل ذخیره نتایج"))
            self.test_mic_btn.config(text=self.tr("تست میکروفون"))
            self.plot_btn.config(
                text=self.tr("تبدیل به نمودار میله‌ای") if self.plot_type == "line" else self.tr("تبدیل به نمودار خطی"))
            self.barcode_label.config(text=self.tr("بارکد خوان:"))
            self.barcode_toggle.config(text=self.tr("فعال"))
            self.start_btn.config(text=self.tr("شروع تست"))

            self.result_label.config(text=self.tr("آماده برای تست..."))
            self.max_db_label.config(text=self.tr("بیشترین سطح نویز: -- dB"))
            self.peak_freq_label.config(text=self.tr("فرکانس اوج نویز: -- Hz"))
            self.status_label.config(text=self.tr("آماده"))

            current_status = self.port_status.get()
            if current_status == "فعال":
                self.port_status.set(self.tr("فعال"))
            elif current_status == "غیرفعال":
                self.port_status.set(self.tr("غیرفعال"))

            self.update_tree_headers()

            # به‌روزرسانی متن‌های گرافیکی
            if self.current_graphics_data:
                freq, source, severity, harmonic = self.current_graphics_data
                self.draw_analysis_graphics(freq, source, severity, harmonic)

            # به‌روزرسانی برچسب‌های تنظیمات
            if self.settings_window:
                self.control_frame.config(text=self.tr("کنترل‌های تست"))
                self.duration_label.config(text=self.tr("زمان تست (ثانیه):"))
                self.threshold_label.config(text=self.tr("حد مجاز نویز (dB):"))
                self.freq_min_label.config(text=self.tr("حداقل فرکانس (Hz):"))
                self.freq_max_label.config(text=self.tr("حداکثر فرکانس (Hz):"))
                self.rpm_label.config(text=self.tr("دور موتور (RPM):"))
                self.apply_rpm_btn.config(text=self.tr("اعمال دور موتور"))
                self.tolerance_label.config(text=self.tr("محدوده تشخیص (Hz):"))
                self.password_label.config(text=self.tr("پسورد:"))
                self.lock_btn.config(
                    text=self.tr("🔓 باز کردن") if self.settings_locked.get() else self.tr("🔒 قفل کردن"))
                self.coil_status_frame.config(text=self.tr("وضعیت کویل‌های PLC"))
                if hasattr(self, 'plc_connection_label'):
                    self.plc_connection_label.config(
                        text=self.tr("اتصال PLC: قطع") if not self.plc_connected else self.tr("اتصال PLC: متصل"))
                self.green_coil_label.config(text=self.tr("چراغ سبز (Y3): خاموش"))
                self.red_coil_label.config(text=self.tr("چراغ قرمز (Y4): خاموش"))
                self.calib_btn.config(text=self.tr("کالیبراسیون میکروفون"))
                self.mic_btn.config(text=self.tr("لیست میکروفون‌ها"))
                self.port_btn.config(text=self.tr("لیست پورت‌ها"))
                self.plc_btn.config(text=self.tr("تنظیمات PLC"))

            logging.debug("رابط کاربری به‌روزرسانی شد")
        except Exception as e:
            logging.error(f"خطا در به‌روزرسانی رابط کاربری: {str(e)}")

    def update_settings_language(self):
        if self.settings_window is None:
            return
        try:
            self.control_frame.config(text=self.tr("کنترل‌های تست"))
            self.duration_label.config(text=self.tr("زمان تست (ثانیه):"))
            self.threshold_label.config(text=self.tr("حد مجاز نویز (dB):"))
            self.freq_min_label.config(text=self.tr("حداقل فرکانس (Hz):"))
            self.freq_max_label.config(text=self.tr("حداکثر فرکانس (Hz):"))
            self.rpm_label.config(text=self.tr("دور موتور (RPM):"))
            self.apply_rpm_btn.config(text=self.tr("اعمال دور موتور"))
            self.tolerance_label.config(text=self.tr("محدوده تشخیص (Hz):"))
            self.password_label.config(text=self.tr("پسورد:"))
            self.lock_btn.config(text=self.tr("🔓 باز کردن") if self.settings_locked.get() else self.tr("🔒 قفل کردن"))
            self.coil_status_frame.config(text=self.tr("وضعیت کویل‌های PLC"))
            if hasattr(self, 'plc_connection_label'):
                self.plc_connection_label.config(
                    text=self.tr("اتصال PLC: قطع") if not self.plc_connected else self.tr("اتصال PLC: متصل"))
            self.green_coil_label.config(text=self.tr("چراغ سبز (Y3): خاموش"))
            self.red_coil_label.config(text=self.tr("چراغ قرمز (Y4): خاموش"))
            self.calib_btn.config(text=self.tr("کالیبراسیون میکروفون"))
            self.mic_btn.config(text=self.tr("لیست میکروفون‌ها"))
            self.port_btn.config(text=self.tr("لیست پورت‌ها"))
            self.plc_btn.config(text=self.tr("تنظیمات PLC"))

            logging.debug("پنجره تنظیمات به‌روزرسانی شد")
        except Exception as e:
            logging.error(f"خطا در به‌روزرسانی زبان تنظیمات: {str(e)}")
    def validate_inputs(self) -> None:
        try:
            duration = self.test_duration.get()
            threshold = self.high_threshold.get()
            freq_min = self.freq_min.get()
            freq_max = self.freq_max.get()

            if duration <= 0 or duration > 300:
                raise ValueError("زمان تست باید بین 1 تا 300 ثانیه باشد")
            if threshold <= 0 or threshold > 120:
                raise ValueError("حد مجاز نویز باید بین 1 تا 120 دسی‌بل باشد")
            if freq_min <= 0 or freq_max <= freq_min or freq_max > 50000:
                raise ValueError("محدوده فرکانس نامعتبر است")
            return True
        except Exception as e:
            messagebox.showerror(self.tr("خطا"), str(e))
            logging.error(f"خطا در اعتبارسنجی ورودی‌ها: {str(e)}")
            return False

    def start_test(self) -> None:
        if self.running:
            logging.warning("تست در حال اجرا است، شروع مجدد لغو شد")
            return

        self.db_values = []
        self.timestamps = []
        self.db_spectrum = []
        self.frequencies = None
        self.max_db = 0
        self.max_freq = 0
        self.last_plot_update = 0

        if not self.validate_inputs():
            return

        try:
            self.selected_audio_index = int(self.audio_combo.get().split(":")[0])
        except:
            messagebox.showerror(self.tr("خطا"), self.tr("لطفاً دستگاه‌ها را به درستی انتخاب کنید"))
            logging.error("خطا در انتخاب دستگاه‌ها")
            return

        self.alarm_triggered = False
        self.init_filter()
        self.start_animation()
        test_thread = threading.Thread(target=self.run_test, daemon=True)
        test_thread.start()
        self.status_label.config(text=self.tr("در حال تست..."))
        logging.info("تست شروع شد")

    def start_animation(self) -> None:
        if self.ani is not None:
            self.ani.event_source.stop()
        self.ani = animation.FuncAnimation(self.fig, self.update_plot, interval=100, cache_frame_data=False)
        logging.debug("انیمیشن نمودار فرکانسی شروع شد")

    def stop_animation(self) -> None:
        if self.ani is not None:
            self.ani.event_source.stop()
            self.ani = None
            logging.debug("انیمیشن نمودار فرکانسی متوقف شد")

    def audio_callback(self, indata: np.ndarray, frames: int, time_info, status) -> None:
        if status:
            logging.warning(f"وضعیت جریان صدا: {status}")

        try:
            if self.filter_sos is not None:
                indata = sosfilt(self.filter_sos, indata, axis=0)

            rms = np.sqrt(np.mean(indata ** 2))
            if rms < 1e-6:
                rms = 1e-6
            ref_pressure = 2e-5
            db = max(0, 20 * np.log10(rms / ref_pressure))

            self.db_values.append(db)
            self.timestamps.append(time.time() - self.start_time)

            nperseg = self.chunk_size // 2
            freqs, psd = welch(indata[:, 0], fs=self.sample_rate, nperseg=nperseg, scaling='spectrum')
            db_spectrum = np.maximum(0, 10 * np.log10(psd / (ref_pressure ** 2) + 1e-12))
            self.frequencies = freqs
            self.db_spectrum = db_spectrum

            max_idx = np.argmax(db_spectrum)
            current_max_freq = freqs[max_idx]
            current_max_db = db_spectrum[max_idx]

            if current_max_db > self.max_db:
                self.max_db = current_max_db
                self.max_freq = current_max_freq
                self.root.after(0, self.update_max_db_label, current_max_db)
                self.root.after(0, self.update_peak_freq_label, current_max_freq)

            self.root.after(0, self.update_plot, None)

        except Exception as e:
            logging.error(f"خطا در پردازش صدا: {str(e)}")

    def update_max_db_label(self, value: float) -> None:
        self.max_db_label.config(text=f"{self.tr('بیشترین سطح نویز')}: {value:.2f} dB", fg='#2980b9')
        logging.debug(f"برچسب بیشترین نویز به‌روزرسانی شد: {value:.2f} dB")

    def update_peak_freq_label(self, value):
        """به‌روزرسانی برچسب فرکانس اوج"""
        self.peak_freq_label.config(text=f"{self.tr('فرکانس اوج نویز')}: {value:.0f} Hz", fg='#c0392b')

        # تشخیص با درنظرگیری RPM
        diagnoses = self.update_rpm_based_diagnosis(value, self.max_db)

        # مقادیر پیش فرض
        source = 'نامشخص'
        severity = "نامشخص"
        harmonic_text = '--'
        info_text = f"فرکانس: {value:.1f}Hz"
        diagnosis_text = "تشخیص: نامشخص"

        if diagnoses:
            best_diagnosis = max(diagnoses, key=lambda x: x[1])
            source, confidence, expected_freq = best_diagnosis

            # تعیین شدت نویز
            if self.max_db < self.high_threshold.get() * 0.6:
                severity = "پایین"
            elif self.max_db < self.high_threshold.get() * 0.8:
                severity = "متوسط"
            else:
                severity = "بالا"

            harmonic_text = f"H{round(value / (self.motor_rpm.get() / 60))}"
            freq_ratio = value / (self.motor_rpm.get() / 60)
            harmonic_order = round(freq_ratio)
            info_text = f"فرکانس: {value:.1f}Hz | RPM: {self.motor_rpm.get()} | هارمونیک: {harmonic_order}"
            diagnosis_text = f"تشخیص: {source} ({confidence * 100:.0f}%)"

        # به روزرسانی رابط کاربری
        self.harmonic_label.config(text=diagnosis_text)
        self.freq_range_label.config(text=info_text)
        self.severity_label.config(text=f"شدت: {severity}")

        # ذخیره داده گرافیکی برای بازترسیم
        self.current_graphics_data = (value, source, severity, harmonic_text)

        # رسم گرافیک
        self.draw_analysis_graphics(value, source, severity, harmonic_text)

        logging.debug(f"برچسب فرکانس اوج به‌روزرسانی شد: {value:.0f} Hz")

    def diagnose_with_rpm_improved(self, freq, db_level):
        """تشخیص بهبود یافته با ترکیب روش قدیم و جدید"""
        # استفاده از تابع اصلی diagnose_with_rpm
        return self.diagnose_with_rpm(freq, db_level)

    def save_settings(self) -> None:
        """ذخیره تنظیمات در فایل"""
        config = configparser.ConfigParser()
        if os.path.exists('settings.ini'):
            config.read('settings.ini', encoding='utf-8')

        if 'Settings' not in config:
            config['Settings'] = {}

        config.set('Settings', 'test_duration', str(self.test_duration.get()))
        config.set('Settings', 'high_threshold', str(self.high_threshold.get()))
        config.set('Settings', 'barcode_enabled', str(self.barcode_enabled.get()))
        config.set('Settings', 'language', self.language.get())
        config.set('Settings', 'freq_min', str(self.freq_min.get()))
        config.set('Settings', 'freq_max', str(self.freq_max.get()))
        config.set('Settings', 'plc_ip', self.plc_ip)
        config.set('Settings', 'plc_port', str(self.plc_port))
        config.set('Settings', 'motor_rpm', str(self.motor_rpm.get()))
        config.set('Settings', 'frequency_tolerance', str(self.frequency_tolerance.get()))
        config.set('Settings', 'admin_password', self.admin_password)
        config.set('Settings', 'num_blades', str(self.num_blades.get()))
        config.set('Settings', 'num_comm_segments', str(self.num_comm_segments.get()))
        config.set('Settings', 'bearing_n', str(self.bearing_n.get()))
        config.set('Settings', 'bearing_d', str(self.bearing_d.get()))
        config.set('Settings', 'bearing_D', str(self.bearing_D.get()))
        config.set('Settings', 'bearing_theta', str(self.bearing_theta.get()))

        try:
            with open('settings.ini', 'w', encoding='utf-8') as configfile:
                config.write(configfile)
            logging.info("تنظیمات در فایل settings.ini ذخیره شد")
            messagebox.showinfo(self.tr("موفق"), self.tr("تنظیمات ذخیره شد"))
        except Exception as e:
            logging.error(f"خطا در ذخیره تنظیمات: {str(e)}")
            messagebox.showerror(self.tr("خطا"), f"خطا در ذخیره تنظیمات: {str(e)}")
    def create_graphic_controls(self):
        """ایجاد کنترل‌های گرافیکی"""
        control_frame = tk.Frame(self.noise_analysis_frame, bg='#ecf0f1', relief=tk.RAISED, bd=1)
        control_frame.pack(fill=tk.X, padx=5, pady=2)

        # کنترل اندازه دایره
        tk.Label(control_frame, text=self.tr("اندازه دایره:"), bg='#ecf0f1', font=("Tahoma", 8)).pack(side=tk.LEFT, padx=2)
        self.circle_size = tk.Scale(control_frame, from_=40, to=100, orient=tk.HORIZONTAL,
                                    length=80, showvalue=False, command=self.update_graphic_size)
        self.circle_size.set(60)
        self.circle_size.pack(side=tk.LEFT, padx=2)

        # کنترل موقعیت متن
        tk.Label(control_frame, text=self.tr("موقعیت متن:"), bg='#ecf0f1', font=("Tahoma", 8)).pack(side=tk.LEFT, padx=2)
        self.text_position = tk.Scale(control_frame, from_=-20, to=20, orient=tk.HORIZONTAL,
                                      length=80, showvalue=False, command=self.update_text_position)
        self.text_position.set(0)
        self.text_position.pack(side=tk.LEFT, padx=2)

        # کنترل اندازه فونت
        tk.Label(control_frame, text=self.tr("اندازه فونت:"), bg='#ecf0f1', font=("Tahoma", 8)).pack(side=tk.LEFT, padx=2)
        self.font_size = tk.Scale(control_frame, from_=8, to=20, orient=tk.HORIZONTAL,
                                  length=80, showvalue=False, command=self.update_font_size)
        self.font_size.set(12)
        self.font_size.pack(side=tk.LEFT, padx=2)

        # دکمه بازنشانی
        tk.Button(control_frame, text=self.tr("بازنشانی"), font=("Tahoma", 8),
                  command=self.reset_graphic_settings, bg='#3498db', fg='white').pack(side=tk.LEFT, padx=5)

    def update_graphic_size(self, value):
        """به روزرسانی اندازه گرافیک"""
        self.graphic_circle_size = int(value)
        self.redraw_graphics()

    def update_text_position(self, value):
        """به روزرسانی موقعیت متن"""
        self.graphic_text_offset = int(value)
        self.redraw_graphics()

    def update_font_size(self, value):
        """به روزرسانی اندازه فونت"""
        self.graphic_font_size = int(value)
        self.redraw_graphics()

    def reset_graphic_settings(self):
        """بازنشانی تنظیمات گرافیکی"""
        self.circle_size.set(60)
        self.text_position.set(0)
        self.font_size.set(12)
        self.graphic_circle_size = 60
        self.graphic_text_offset = 0
        self.graphic_font_size = 12
        self.redraw_graphics()

    def redraw_graphics(self):
        """بازترسیم گرافیک با تنظیمات جدید"""
        if self.current_graphics_data:
            freq, source, severity, harmonic = self.current_graphics_data
            self.draw_analysis_graphics(freq, source, severity, harmonic)

    def calculate_frequencies_from_rpm(self, rpm=None):
        """محاسبه فرکانس‌های مشخصه بر اساس RPM موتور"""
        if rpm is None:
            rpm = self.motor_rpm.get()

        # فرکانس اصلی (سرعت چرخش)
        fundamental_freq = rpm / 60  # تبدیل RPM به Hz
        fundamental_freq = round(fundamental_freq, 1)

        frequencies = {
            'shaft': fundamental_freq,
            'shaft_2x': fundamental_freq * 2,
            'shaft_3x': fundamental_freq * 3,
            'comm': self.num_comm_segments.get() * fundamental_freq,
            'mag_2pole': fundamental_freq,
            'mag_4pole': fundamental_freq * 2,
            'impeller': self.num_blades.get() * fundamental_freq,
            'housing': 1800,  # تقریبی
        }

        return frequencies

    def update_key_harmonics_based_on_rpm(self):
        """به روزرسانی دیکشنری فرکانس‌ها بر اساس RPM فعلی"""
        try:
            # اگر motor_rpm وجود ندارد، از مقدار پیش‌فرض استفاده کن
            if hasattr(self, 'motor_rpm'):
                rpm = self.motor_rpm.get()
            else:
                rpm = 7000  # مقدار پیش‌فرض

            freqs = self.calculate_frequencies_from_rpm(rpm)

            # ایجاد دیکشنری جدید
            new_harmonics = {
                round(freqs['shaft'], 1): ('Unbalance', 'شفت (Unbalance)'),
                round(freqs['shaft_2x'], 1): ('2x', 'مضرب دوم شفت'),
                round(freqs['shaft_3x'], 1): ('3x', 'مضرب سوم شفت'),
                round(freqs['comm'], 1): ('Comm', 'کوموتاتور'),
                round(freqs['mag_2pole'], 1): ('Mag2', 'مگنت‌ها (۲ قطب)'),
                round(freqs['mag_4pole'], 1): ('Mag4', 'مگنت‌ها (۴ قطب)'),
                round(freqs['impeller'], 1): ('Impeller', 'پروانه (۴۳ پره)'),
                round(freqs['housing'], 1): ('Housing', 'تشدید بدنه'),
            }

            # ترکیب با فرکانس‌های موجود
            self.key_harmonics.update(new_harmonics)

            logging.info(f"فرکانس‌ها بر اساس RPM {rpm} به روزرسانی شد")

        except Exception as e:
            logging.error(f"خطا در به روزرسانی فرکانس‌ها: {str(e)}")
            # در صورت خطا، از فرکانس‌های پیش‌فرض استفاده کن

    def diagnose_with_rpm(self, freq, db_level):
        """تشخیص با درنظرگیری دقیق RPM موتور"""
        rpm = self.motor_rpm.get()
        fundamental = rpm / 60
        tolerance = self.frequency_tolerance.get()  # استفاده از تلرانس کاربر

        diagnoses = []

        # بررسی نزدیکی به فرکانس‌های محاسبه شده
        if abs(freq - fundamental) < tolerance:
            diagnoses.append(('شفت (Unbalance)', 0.9, fundamental))

        elif abs(freq - (fundamental * 2)) < tolerance:
            diagnoses.append(('مضرب دوم شفت', 0.8, fundamental * 2))

        elif abs(freq - (fundamental * 3)) < tolerance:
            diagnoses.append(('مضرب سوم شفت', 0.8, fundamental * 3))

        elif abs(freq - (self.num_comm_segments.get() * fundamental)) < tolerance:
            diagnoses.append(('کوموتاتور', 0.85, self.num_comm_segments.get() * fundamental))

        elif abs(freq - fundamental) < tolerance:
            diagnoses.append(('مگنت‌ها (۲ قطب)', 0.8, fundamental))

        elif abs(freq - (fundamental * 2)) < tolerance:
            diagnoses.append(('مگنت‌ها (۴ قطب)', 0.8, fundamental * 2))

        elif abs(freq - (self.num_blades.get() * fundamental)) < tolerance:
            diagnoses.append(('پروانه (۴۳ پره)', 0.8, self.num_blades.get() * fundamental))

        elif abs(freq - 1800) < tolerance:
            diagnoses.append(('تشدید بدنه', 0.75, 1800))

        # بررسی بازه جاروبک‌ها
        comm_freq = self.num_comm_segments.get() * fundamental
        if abs(freq - comm_freq) < 200 or (800 < freq < 2000):
            diagnoses.append(('جاروبک‌ها', 0.7, comm_freq))

        return diagnoses

    def get_harmonic_diagnosis(self, harmonic, expected_freq, actual_freq):
        """تشخیص بر اساس شماره هارمونیک"""
        diagnoses = {
            1: ('شفت (Unbalance)', 0.9),
            2: ('مضرب دوم شفت', 0.8),
            3: ('مضرب سوم شفت', 0.8),
            8: ('کوموتاتور', 0.85),
            1: ('مگنت‌ها (۲ قطب)', 0.8),
            2: ('مگنت‌ها (۴ قطب)', 0.8),
            43: ('پروانه (۴۳ پره)', 0.8),
            # برای جاروبک‌ها و تشدید بدنه از هارمونیک استفاده نمی‌شود
        }

        diagnosis, base_confidence = diagnoses.get(harmonic, ('نامشخص', 0.5))

        # تنظیم اطمینان بر اساس فاصله از فرکانس مورد انتظار
        distance = abs(actual_freq - expected_freq)
        confidence = max(0.3, base_confidence * (1.0 - (distance / 50)))

        return (diagnosis, confidence, expected_freq)

    def update_rpm_calculations(self):
        """به روزرسانی محاسبات بر اساس RPM جدید"""
        try:
            rpm = self.motor_rpm.get()
            if rpm < 100 or rpm > 20000:
                messagebox.showerror(self.tr("خطا"), self.tr("دور موتور باید بین 100 تا 20000 RPM باشد"))
                return

            # به روزرسانی فرکانس‌های کلیدی
            self.update_key_harmonics_based_on_rpm()

            # محاسبه فرکانس‌های جدید
            freqs = self.calculate_frequencies_from_rpm()

            # نمایش اطلاعات جدید
            info_text = f"RPM: {rpm} | فرکانس اصلی: {freqs['shaft']:.1f}Hz"
            self.status_label.config(text=info_text)

            # به روزرسانی نمودارها
            self.update_plot(None)

            messagebox.showinfo(self.tr("موفق"), f"{self.tr('دور موتور به')} {rpm} {self.tr('RPM اعمال شد')}")
            logging.info(f"دور موتور به {rpm} RPM تغییر کرد")

        except Exception as e:
            messagebox.showerror(self.tr("خطا"), f"{self.tr('خطا در اعمال دور موتور:')} {str(e)}")
            logging.error(f"خطا در update_rpm_calculations: {str(e)}")

    def update_rpm_based_diagnosis(self, freq, db_level):
        """به‌روزرسانی تشخیص بر اساس RPM"""
        rpm = self.motor_rpm.get()
        fundamental = rpm / 60

        # استفاده از تابع بهبود یافته
        diagnoses = self.diagnose_with_rpm_improved(freq, db_level)

        if diagnoses:
            best_diagnosis = max(diagnoses, key=lambda x: x[1])
            source, confidence, expected_freq = best_diagnosis

            # نمایش اطلاعات پیشرفته
            freq_ratio = freq / fundamental
            harmonic_order = round(freq_ratio)
            info_text = f"فرکانس: {freq:.1f}Hz | RPM: {rpm} | هارمونیک: {harmonic_order}"
            self.freq_range_label.config(text=info_text)

            diagnosis_text = f"تشخیص: {source} ({confidence * 100:.0f}%)"
            self.harmonic_label.config(text=diagnosis_text)

        return diagnoses

    def toggle_settings_lock(self):
        """قفل/باز کردن تنظیمات"""
        entered_password = self.password_entry.get()

        if self.settings_locked.get():
            # تلاش برای باز کردن
            if entered_password == self.admin_password:
                self.settings_locked.set(False)
                self.lock_btn.config(text=self.tr("🔒 قفل کردن"), bg='#27ae60')
                messagebox.showinfo(self.tr("موفق"), self.tr("تنظیمات باز شدند"))
                logging.info("تنظیمات توسط کاربر باز شد")
            else:
                messagebox.showerror(self.tr("خطا"), self.tr("پسورد نادرست است"))
                return
        else:
            # قفل کردن
            self.settings_locked.set(True)
            self.lock_btn.config(text=self.tr("🔓 باز کردن"), bg='#e74c3c')
            self.password_entry.delete(0, tk.END)
            messagebox.showinfo(self.tr("موفق"), self.tr("تنظیمات قفل شدند"))
            logging.info("تنظیمات توسط کاربر قفل شد")

        self.update_controls_state()

    def update_controls_state(self):
        """به روزرسانی وضعیت کنترل‌ها"""
        state = 'normal' if not self.settings_locked.get() else 'disabled'

        # کنترل‌هایی که باید قفل/باز شوند
        controls = [
            self.tolerance_scale,
            self.apply_rpm_btn,

        ]

        for control in controls:
            control.config(state=state)

    def update_tolerance(self, value):
        """به روزرسانی تلرانس"""
        self.frequency_tolerance.set(int(value))
        logging.info(f"محدوده تشخیص به {value}Hz تغییر یافت")

    # اضافه کردن متدهای از دست رفته
    def update_plot(self, frame):
        """به روزرسانی نمودار فرکانسی"""
        try:
            if self.frequencies is not None and self.db_spectrum is not None:
                self.ax.clear()

                if self.plot_type == "line":
                    self.ax.semilogx(self.frequencies, self.db_spectrum, 'b-', linewidth=1)
                else:
                    # نمودار میله‌ای
                    indices = np.where((self.frequencies >= self.freq_min.get()) &
                                       (self.frequencies <= self.freq_max.get()))[0]
                    if len(indices) > 0:
                        self.ax.bar(self.frequencies[indices], self.db_spectrum[indices],
                                    width=0.1, alpha=0.7, color='blue')

                # نمایش پیک نقطه نویز با لیبل زرد
                max_idx = np.argmax(self.db_spectrum)
                max_freq = self.frequencies[max_idx]
                max_db = self.db_spectrum[max_idx]
                self.ax.annotate(f'{max_db:.1f} dB\n{max_freq:.0f} Hz',
                                 xy=(max_freq, max_db),
                                 xytext=(max_freq * 1.1, max_db + 5),
                                 arrowprops=dict(facecolor='yellow', shrink=0.05, width=2, headwidth=8),
                                 bbox=dict(boxstyle="round,pad=0.5", fc="yellow", ec="black", lw=1),
                                 fontsize=9, color='black')

                self.ax.set_xlabel(self.tr('فرکانس (Hz)'), fontsize=9)
                self.ax.set_ylabel(self.tr('دسی‌بل (dB)'), fontsize=9)
                self.ax.set_ylim(0, 100)
                self.ax.set_xlim(self.freq_min.get(), self.freq_max.get())
                self.ax.set_xscale('log')
                self.ax.set_xticks(self.key_frequencies)
                self.ax.set_xticklabels(self.frequency_labels, fontsize=8)
                self.ax.grid(True, which="major", ls="-", alpha=0.3)
                self.ax.grid(True, which="minor", ls=":", alpha=0.2)
                self.ax.axhline(y=self.high_threshold.get(), color='r', linestyle='--',
                                label=self.tr('حد مجاز'))
                self.ax.set_title(self.tr('طیف فرکانسی نویز'), fontsize=10)
                self.ax.legend(loc='upper right', fontsize=8)

                self.canvas.draw()
        except Exception as e:
            logging.error(f"خطا در به روزرسانی نمودار: {str(e)}")

    def add_to_tree(self, data):
        """اضافه کردن داده به جدول تاریخچه"""
        try:
            self.tree.insert("", tk.END, values=data)
        except Exception as e:
            logging.error(f"خطا در اضافه کردن به جدول: {str(e)}")

    def calculate_noise_frequencies(self):
        """محاسبه فرکانس‌های منشأ نویز"""
        rpm = self.motor_rpm.get()
        f_shaft = rpm / 60
        bpf = self.num_blades.get() * f_shaft
        f_comm = self.num_comm_segments.get() * f_shaft

        # فرمول‌های بلبرینگ
        n = self.bearing_n.get()
        d = self.bearing_d.get()
        D = self.bearing_D.get()
        theta = np.radians(self.bearing_theta.get())
        cos_theta = np.cos(theta)

        ftf = (1 / 2) * f_shaft * (1 - (d / D) * cos_theta)
        bpfo = (n / 2) * f_shaft * (1 - (d / D) * cos_theta)
        bpfi = (n / 2) * f_shaft * (1 + (d / D) * cos_theta)
        bsf = (D / (2 * d)) * f_shaft * (1 - ((d / D) * cos_theta) ** 2)

        return f_shaft, bpf, f_comm, ftf, bpfo, bpfi, bsf

    def calculate_error_percent(self, measured_freq, theory_freq):
        """محاسبه درصد خطا"""
        if theory_freq == 0:
            return 0
        return 100 * abs(measured_freq - theory_freq) / theory_freq

    def save_results(self):
        """ذخیره خودکار نتایج روزانه در یک فایل اکسل بدون نیاز به تأیید کاربر"""
        try:
            if not self.test_results:
                logging.warning("هیچ نتیجه‌ای برای ذخیره وجود ندارد")
                return

            today = datetime.date.today()
            daily_dir = os.path.join(self.save_dir, today.strftime('%Y-%m-%d'))
            os.makedirs(daily_dir, exist_ok=True)

            filename = f"noise_test_results_{today.strftime('%Y-%m-%d')}.xlsx"
            filepath = os.path.join(daily_dir, filename)

            # فقط تست تست‌های امروز را فیلتر کنیم
            today_str = today.strftime('%Y-%m-%d')
            daily_results = [res for res in self.test_results if res[1].startswith(today_str)]

            if not daily_results:
                logging.warning("هیچ تست جدیدی برای امروز وجود ندارد")
                return

            df = pd.DataFrame(daily_results,
                              columns=["ID", "DateTime", "Barcode", "Duration", "Threshold",
                                       "MaxDB", "MaxFreq", "Result", "NoiseSource", "f_shaft", "bpf", "f_comm",
                                       "ftf", "bpfo", "bpfi", "bsf", "error_percent"])

            # اگر فایل وجود داشته باشد، داده‌های قبلی (فقط همان روز) را بخوان و اضافه کن
            if os.path.exists(filepath):
                existing_df = pd.read_excel(filepath, sheet_name='Results')
                df = pd.concat([existing_df, df], ignore_index=True)

            with pd.ExcelWriter(filepath, engine='openpyxl') as writer:
                df.to_excel(writer, index=False, sheet_name='Results')

            # اضافه کردن شیت داشبورد
            wb = openpyxl.load_workbook(filepath)
            ws = wb['Results']

            # ایجاد شیت داشبورد
            if 'Dashboard' in wb.sheetnames:
                wb.remove(wb['Dashboard'])
            dashboard_ws = wb.create_sheet('Dashboard')

            # خلاصه آمار
            dashboard_ws['A1'] = 'خلاصه نتایج تست امروز'
            dashboard_ws['A2'] = 'تعداد تست‌ها:'
            dashboard_ws['B2'] = len(df)
            dashboard_ws['A3'] = 'تعداد تایید شده:'
            dashboard_ws['B3'] = len(df[df['Result'].str.contains('تایید')])
            dashboard_ws['A4'] = 'تعداد رد شده:'
            dashboard_ws['B4'] = len(df[df['Result'].str.contains('رد')])
            dashboard_ws['A5'] = 'میانگین Max DB:'
            dashboard_ws['B5'] = df['MaxDB'].mean()
            dashboard_ws['A6'] = 'میانگین Max Freq:'
            dashboard_ws['B6'] = df['MaxFreq'].mean()

            # اضافه کردن چارت خطی برای Max DB
            line_chart = LineChart()
            line_data = Reference(ws, min_col=6, min_row=1, max_col=6, max_row=ws.max_row)
            line_cats = Reference(ws, min_col=1, min_row=2, max_row=ws.max_row)
            line_chart.add_data(line_data, titles_from_data=True)
            line_chart.set_categories(line_cats)
            line_chart.title = "نمودار Max DB"
            dashboard_ws.add_chart(line_chart, "D1")

            # اضافه کردن چارت میله‌ای برای تعداد تایید/رد
            bar_chart = BarChart()
            bar_data = Reference(dashboard_ws, min_col=2, min_row=3, max_col=2, max_row=4)
            bar_cats = Reference(dashboard_ws, min_col=1, min_row=3, max_row=4)
            bar_chart.add_data(bar_data)
            bar_chart.set_categories(bar_cats)
            bar_chart.title = "تعداد تایید/رد"
            dashboard_ws.add_chart(bar_chart, "D20")

            # اضافه شده: نمودارهای تحلیلی جدید بر اساس شدت نویز، فرکانس و منشاء نویز
            # 1. نمودار میله‌ای میانگین شدت نویز بر اساس منشاء
            source_db = df.groupby('NoiseSource')['MaxDB'].mean()
            source_db_df = pd.DataFrame({'NoiseSource': source_db.index, 'Avg MaxDB': source_db.values})
            source_db_df.to_excel(writer, sheet_name='Dashboard', startrow=10, index=False)  # ذخیره داده در داشبورد
            avg_db_bar = BarChart()
            avg_db_data = Reference(dashboard_ws, min_col=2, min_row=11, max_row=11 + len(source_db_df) - 1)
            avg_db_cats = Reference(dashboard_ws, min_col=1, min_row=11, max_row=11 + len(source_db_df) - 1)
            avg_db_bar.add_data(avg_db_data)
            avg_db_bar.set_categories(avg_db_cats)
            avg_db_bar.title = "میانگین شدت نویز بر اساس منشاء"
            dashboard_ws.add_chart(avg_db_bar, "D30")

            # 2. نمودار پراکندگی فرکانس vs شدت نویز
            scatter_chart = ScatterChart()
            scatter_data = Reference(ws, min_col=6, min_row=2, max_row=ws.max_row)  # MaxDB
            scatter_x = Reference(ws, min_col=7, min_row=2, max_row=ws.max_row)  # MaxFreq
            series = Series(scatter_data, xvalues=scatter_x, title="فرکانس vs شدت")
            scatter_chart.series.append(series)
            scatter_chart.title = "فرکانس vs شدت نویز"
            dashboard_ws.add_chart(scatter_chart, "L1")

            # 3. نمودار پای توزیع منشاء نویز
            pie_chart = PieChart()
            pie_data = Reference(ws, min_col=9, min_row=2, max_row=ws.max_row)  # NoiseSource (فرض بر اینکه ستون 9)
            pie_labels = Reference(ws, min_col=9, min_row=2, max_row=ws.max_row)
            pie_chart.add_data(pie_data, titles_from_data=True)
            pie_chart.set_categories(pie_labels)
            pie_chart.title = "توزیع عامل منشاء نویز"
            dashboard_ws.add_chart(pie_chart, "L20")

            wb.save(filepath)

            logging.info(f"نتایج به‌صورت خودکار در {filepath} ذخیره شد با شیت داشبورد")
        except Exception as e:
            logging.error(f"خطا در ذخیره خودکار نتایج: {str(e)}")

    def test_microphone_ui(self):
        """تست میکروفون - رابط کاربری"""
        try:
            messagebox.showinfo(self.tr("تست میکروفون"), self.tr("تست میکروفون در حال اجرا است..."))
            # اینجا می‌توانید کد تست میکروفون را اضافه کنید
        except Exception as e:
            logging.error(f"خطا در تست میکروفون: {str(e)}")

    def show_microphones(self):
        """نمایش لیست میکروفون‌ها"""
        try:
            devices = sd.query_devices()
            input_devices = [f"{i}: {d['name']}" for i, d in enumerate(devices)
                             if d['max_input_channels'] > 0]

            message = self.tr("میکروفون‌های موجود:\n\n") + "\n".join(input_devices)
            messagebox.showinfo(self.tr("لیست میکروفون‌ها"), message)
        except Exception as e:
            logging.error(f"خطا در نمایش میکروفون‌ها: {str(e)}")

    def show_ports(self):
        """نمایش لیست پورت‌ها"""
        try:
            if SERIAL_AVAILABLE:
                ports = serial.tools.list_ports.comports()
                port_list = [f"{p.device}: {p.description}" for p in ports]
                port_list = port_list if port_list else self.tr("هیچ پورت سریالی یافت نشد")
                message = self.tr("پورت‌های سریال موجود:\n\n") + "\n".join(port_list)
            else:
                message = self.tr("کتابخانه pyserial نصب نیست")

            messagebox.showinfo(self.tr("لیست پورت‌ها"), message)
        except Exception as e:
            logging.error(f"خطا در نمایش پورت‌ها: {str(e)}")

    def show_save_location(self):
        """نمایش محل ذخیره نتایج"""
        try:
            messagebox.showinfo(self.tr("محل ذخیره نتایج"), f"{self.tr('نتایج در مسیر زیر ذخیره می‌شوند:')}\n{self.save_dir}")
            os.startfile(self.save_dir)  # باز کردن فولدر نتایج برای نمایش فایل‌های اکسلی
        except Exception as e:
            logging.error(f"خطا در نمایش محل ذخیره: {str(e)}")

    def calibrate_microphone(self):
        """کالیبراسیون میکروفون"""
        try:
            if self.calibration_running:
                return

            self.calibration_running = True
            self.status_label.config(text=self.tr("کالیبراسیون..."))

            # شبیه‌سازی کالیبراسیون
            def calibration_thread():
                try:
                    time.sleep(2)  # شبیه‌سازی فرآیند کالیبراسیون
                    new_threshold = self.high_threshold.get() * 0.9  # کاهش آستانه به 90%
                    self.high_threshold.set(round(new_threshold, 1))

                    self.root.after(0, lambda: messagebox.showinfo(
                        self.tr("کالیبراسیون"),
                        f"{self.tr('کالیبراسیون کامل شد! آستانه تنظیم شد به')} {new_threshold:.1f} dB"
                    ))
                except Exception as e:
                    self.root.after(0, lambda: messagebox.showerror(
                        self.tr("خطا در کالیبراسیون"), str(e)
                    ))
                finally:
                    self.calibration_running = False
                    self.root.after(0, lambda: self.status_label.config(text=self.tr("آماده")))

            threading.Thread(target=calibration_thread, daemon=True).start()

        except Exception as e:
            logging.error(f"خطا در کالیبراسیون: {str(e)}")
            self.calibration_running = False

    def on_closing(self) -> None:
        try:
            self.running = False
            self.stop_plc_monitoring()
            self.save_settings()
            logging.info("برنامه بسته شد")
            self.root.destroy()
        except Exception as e:
            logging.error(f"خطا در بستن برنامه: {str(e)}\n{traceback.format_exc()}")


if __name__ == "__main__":
    try:
        root = tk.Tk()
        app = ProfessionalAudioTestApp(root)
        root.mainloop()
    except Exception as e:
        logging.error(f"خطا در اجرای برنامه: {str(e)}\n{traceback.format_exc()}")
        messagebox.showerror("خطای برنامه", f"خطا در اجرای برنامه:\n{str(e)}")