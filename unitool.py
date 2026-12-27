# UniTool — показывает, что занимает место на диске, и помогает его освободить.
# Запуск: python unitool.py
#
# Программа состоит из таких частей (они идут в файле по порядку):
#   1. Настройки, цвета и маленькие помощники.
#   2. Защита — решает, что удалять нельзя.
#   3. Подсчёт размеров папок (быстрый, в несколько потоков).
#   4. Анализ диска: большие файлы, типы, старые файлы, дубликаты.
#   5. Установленные программы и их удаление.
#   6. Очистка мусора и Корзины.
#   7. Автозагрузка.
#   8. Окно программы: вкладки, карточки дисков, тёмная тема.

# "import" подключает готовые инструменты, которые уже есть в Python.
import csv                        # таблицы, которые открывает Excel
import atexit                     # выполнить уборку при закрытии программы
import base64                     # превращает картинку в текст для tkinter
import concurrent.futures       # несколько "работников" для сравнения файлов
import ctypes                     # позволяет вызывать функции самой Windows
import hashlib                    # "отпечатки" файлов: у одинаковых файлов они совпадают
import html                       # делает текст безопасным для веб-страницы (отчёт)
import heapq                     # "куча": хранит только самые большие элементы
import json                       # хранение настроек в файле
import math                       # круги и углы для значка
import os                         # работа с файлами и папками
import queue                      # очередь папок, которые ждут своего работника
import re                         # поиск по шаблону в тексте
import shutil                     # удаление папок и данные о диске
import string                     # отсюда берём алфавит, чтобы перебрать диски C:, D: ...
import struct                     # упаковка чисел в байты (для картинок)
import subprocess                 # запуск Проводника
import sys                        # сведения о самом Python
import threading                  # "второй работник", который считает, пока окно отвечает
import time                       # время и даты
import tkinter as tk              # окна и кнопки
import winreg                     # чтение "реестра" — базы данных настроек Windows
import zlib                       # сжатие для PNG-картинки значка
from ctypes import wintypes       # типы данных Windows (окна, сообщения)
from tkinter import filedialog, messagebox, simpledialog, ttk


# ---------------------------------------------------------------------------
# ЧАСТЬ 1. Настройки, цвета и маленькие помощники
# ---------------------------------------------------------------------------

# Сколько строк показывать в списке папок. Если файлов сто тысяч, окно бы зависло,
# поэтому показываем только самые большие.
MAX_ROWS = 2000

# Служебные номера, которыми Windows помечает файлы и папки.
ATTR_DIRECTORY = 0x10             # это папка
ATTR_OFFLINE = 0x1000             # файл лежит в облаке, а не на диске
ATTR_RECALL_ON_ACCESS = 0x400000  # то же самое (так помечает OneDrive)
TAG_SYMLINK = 0xA000000C          # символическая ссылка
TAG_JUNCTION = 0xA0000003         # "соединение" — другой вид ссылки на папку

# Цвета двух тем. Записаны в виде #RRGGBB: красный, зелёный, синий.
LIGHT = {
    "BG": "#f3f5fa", "CARD": "#ffffff", "HEADER": "#1f2a44", "ACCENT": "#2f6fe4",
    "TEXT": "#1c2333", "MUTED": "#6b7487", "TRACK": "#e3e8f2", "BORDER": "#dfe4ee",
    "TOOL": "#e6ebf5", "TOOL_HOVER": "#d6ddec", "TAB": "#dfe5f1", "HEADING": "#e9edf5",
    "HEADING_HOVER": "#dde3f0", "SELECT": "#dbe8fb", "SCROLL": "#c9d1e3", "FIELD": "#ffffff",
}
DARK = {
    "BG": "#12161f", "CARD": "#1b2130", "HEADER": "#0c1018", "ACCENT": "#6aa3ff",
    "TEXT": "#e6eaf4", "MUTED": "#8f9ab3", "TRACK": "#2c3447", "BORDER": "#2a3246",
    "TOOL": "#2a3246", "TOOL_HOVER": "#35405a", "TAB": "#171c29", "HEADING": "#242c3f",
    "HEADING_HOVER": "#2d374f", "SELECT": "#2c4a7a", "SCROLL": "#3a4560", "FIELD": "#232b3d",
}
T = dict(LIGHT)   # текущая тема; при переключении содержимое заменяется

# Цвета, одинаковые в обеих темах.
COLOR_BTN_ACCENT = "#2f6fe4"
COLOR_BTN_ACCENT_DARK = "#2559bd"
COLOR_DANGER = "#d64545"
COLOR_DANGER_DARK = "#b33636"
COLOR_GREEN = "#2fa36b"
COLOR_ORANGE = "#e8912a"
COLOR_BLUE = "#2f7de1"

# Цвета оформления на выбор: название -> (светлая тема, тёмная тема, кнопки, кнопки при наведении).
ACCENTS = {
    "Синий": ("#2f6fe4", "#6aa3ff", "#2f6fe4", "#2559bd"),
    "Зелёный": ("#1f9d6b", "#4cd6a0", "#1f9d6b", "#177a52"),
    "Фиолетовый": ("#7a52e0", "#a68bff", "#7a52e0", "#5f3bc2"),
    "Оранжевый": ("#e07a1f", "#ffa04d", "#e07a1f", "#b86012"),
    "Розовый": ("#d6458a", "#ff7ab6", "#d6458a", "#ad326c"),
}


def set_accent_colors(name, dark):
    """Применяет выбранный цвет оформления к кнопкам, меню и полоскам."""
    global COLOR_BTN_ACCENT, COLOR_BTN_ACCENT_DARK, COLOR_BLUE
    light, night, button, hover = ACCENTS.get(name, ACCENTS["Синий"])
    T["ACCENT"] = night if dark else light
    COLOR_BTN_ACCENT, COLOR_BTN_ACCENT_DARK = button, hover
    COLOR_BLUE = T["ACCENT"]


# Здоровье диска считается по данным самого диска, которые отдаёт Windows (состояние,
# температура, износ, ошибки), а не по свободному месту. Скрипт для PowerShell:
DISK_SCRIPT = r'''
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$ErrorActionPreference = 'SilentlyContinue'
$letters = @{}
Get-Partition | Where-Object { $_.DriveLetter } | ForEach-Object {
    $key = [string]$_.DiskNumber
    if (-not $letters.ContainsKey($key)) { $letters[$key] = @() }
    $letters[$key] += [string]$_.DriveLetter
}
$result = @(Get-PhysicalDisk | ForEach-Object {
    $r = $_ | Get-StorageReliabilityCounter
    [pscustomobject]@{
        Name = $_.FriendlyName; Media = [string]$_.MediaType; Bus = [string]$_.BusType
        Health = [string]$_.HealthStatus; Oper = (@($_.OperationalStatus) -join ',')
        Size = $_.Size; Id = [string]$_.DeviceId; Letters = @($letters[[string]$_.DeviceId])
        Temp = $r.Temperature; Wear = $r.Wear; Hours = $r.PowerOnHours
        ReadErr = $r.ReadErrorsTotal; WriteErr = $r.WriteErrorsTotal
    }
})
ConvertTo-Json -InputObject $result -Compress -Depth 4
'''
HEALTH_WORDS = {"healthy": "исправен", "warning": "есть предупреждения", "unhealthy": "неисправен"}


def read_disk_health():
    """Спрашивает у Windows про настоящее состояние физических дисков.
    Возвращает список дисков или None, если спросить не получилось."""
    try:
        run = subprocess.run(
            ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", DISK_SCRIPT],
            capture_output=True, timeout=45, creationflags=0x08000000)   # 0x08000000: без чёрного окна
        text = run.stdout.decode("utf-8", errors="replace").strip()
        data = json.loads(text) if text else []
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    return [data] if isinstance(data, dict) else data


def disk_letters(disk):
    """Буквы разделов (C, E...), которые лежат на этом физическом диске."""
    letters = disk.get("Letters") or []
    return [letters.upper()] if isinstance(letters, str) else [str(letter).upper() for letter in letters]


def disk_health_score(disk):
    """Оценка здоровья от 0 до 100 по данным диска. None, если Windows не сказала состояние."""
    base = {"healthy": 100, "warning": 55, "unhealthy": 15}.get(str(disk.get("Health", "")).strip().lower())
    if base is None:
        return None
    score = base
    if str(disk.get("Oper") or "OK").strip().lower() not in ("ok", ""):
        score -= 20                                       # диск сообщает о необычном состоянии
    wear = disk.get("Wear")
    if isinstance(wear, (int, float)):
        score -= wear * 0.4                               # износ SSD в процентах
    temp = disk.get("Temp")
    if isinstance(temp, (int, float)) and temp > 0:
        score -= 20 if temp >= 70 else 10 if temp >= 60 else 4 if temp >= 50 else 0
    errors = (disk.get("ReadErr") or 0) + (disk.get("WriteErr") or 0)
    score -= 25 if errors > 100 else 10 if errors > 0 else 0
    return max(0, round(score))


# Достижения: (ключ, значок, название, что сделать).
ACHIEVEMENTS = [
    ("first_scan", "🔍", "Разведчик", "Сделай первый анализ диска"),
    ("first_clean", "🧹", "Первая уборка", "Очисти мусор на вкладке «Очистка»"),
    ("first_delete", "🗑", "Решительный", "Отправь файл в Корзину"),
    ("dups", "👯", "Охотник за копиями", "Найди дубликаты файлов"),
    ("map", "🗺", "Картограф", "Построй карту диска"),
    ("search", "🔎", "Следопыт", "Найди файл через поиск"),
    ("gb1", "🧽", "Гигабайт свободы", "Освободи 1 ГБ места"),
    ("night", "🌙", "Ночной режим", "Включи тёмную тему"),
    ("color", "🎨", "Дизайнер", "Смени цвет оформления"),
    ("report", "📄", "Отчётник", "Сохрани отчёт о диске"),
    ("startup", "🚀", "Быстрый старт", "Отключи программу в автозагрузке"),
    ("uninstall", "📦", "Освободитель", "Запусти удаление программы"),
]

FONT = "Segoe UI"

# Настройки (пока только тема) хранятся в файле в папке AppData.
SETTINGS_FILE = os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), "UniTool", "settings.json")


def load_settings():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as file:
            return json.load(file)
    except (OSError, ValueError):
        return {}


def save_settings(settings):
    try:
        os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
        with open(SETTINGS_FILE, "w", encoding="utf-8") as file:
            json.dump(settings, file)
    except OSError:
        pass  # не смогли сохранить — не страшно, просто тема не запомнится


def format_size(size):
    """Превращает число байт в понятный текст, например 1536 -> '1.5 КБ'."""
    value = float(size)
    for unit in ("Б", "КБ", "МБ", "ГБ"):
        if value < 1024:
            return f"{value:.0f} {unit}" if unit == "Б" else f"{value:.1f} {unit}"
        value /= 1024
    return f"{value:.1f} ТБ"


def format_date(stamp):
    """Превращает время из файла в дату вида 31.12.2025."""
    try:
        return time.strftime("%d.%m.%Y", time.localtime(stamp))
    except (OSError, OverflowError, ValueError):
        return "—"


def share_color(percent):
    """Цвет полоски для доли: чем больше доля, тем тревожнее цвет."""
    if percent >= 40:
        return COLOR_DANGER
    if percent >= 15:
        return COLOR_ORANGE
    return COLOR_BLUE


def relative_color(percent):
    """Цвет полоски, когда размер сравнивается с самым большим в списке."""
    if percent >= 60:
        return COLOR_DANGER
    if percent >= 25:
        return COLOR_ORANGE
    return COLOR_BLUE


def disk_color(percent):
    """Цвет полоски для диска: зелёный — места много, красный — почти нет."""
    if percent >= 90:
        return COLOR_DANGER
    if percent >= 70:
        return COLOR_ORANGE
    return COLOR_GREEN


class BarFactory:
    """Рисует маленькие картинки-полоски. В таблицу tkinter нельзя вставить
    настоящую полоску, зато можно вставить картинку. Готовые картинки хранятся
    в памяти, чтобы не рисовать одну и ту же много раз."""

    def __init__(self, master, scale):
        self.master = master
        self.width = int(150 * scale)
        self.height = int(12 * scale)
        self.cache = {}

    def get(self, percent, color):
        step = max(0, min(100, round(percent)))   # полоска меняется шагами по 1%
        key = (step, color)
        if key not in self.cache:
            image = tk.PhotoImage(master=self.master, width=self.width, height=self.height)
            image.put(T["TRACK"], to=(0, 0, self.width, self.height))   # пустая дорожка
            filled = round(self.width * step / 100)
            if step > 0:
                filled = max(filled, 3)                                  # чтобы малое было видно
                image.put(color, to=(0, 0, filled, self.height))         # закрашенная часть
            self.cache[key] = image
        return self.cache[key]


def reveal_in_explorer(path):
    """Открывает Проводник и выделяет в нём файл или папку."""
    if os.path.exists(path):
        subprocess.Popen(f'explorer /select,"{os.path.normpath(path)}"')


# ---------------------------------------------------------------------------
# ЧАСТЬ 2. Защита: что удалять нельзя
# ---------------------------------------------------------------------------

# Папки в корне любого диска (C:\Windows и т.п.). Нельзя удалять и их,
# и всё, что лежит внутри. Имена написаны маленькими буквами, потому что
# Windows не различает "Windows" и "WINDOWS".
SYSTEM_ROOT_NAMES = {
    "windows", "windows.old", "program files", "program files (x86)",
    "program files (arm)", "programdata", "windowsapps", "documents and settings",
    "$recycle.bin", "system volume information", "recovery", "boot", "efi",
    "perflogs", "config.msi", "msocache", "$winreagent", "$windows.~bt", "$windows.~ws",
    # Системные файлы, которые лежат прямо на диске C:
    "pagefile.sys", "hiberfil.sys", "swapfile.sys", "bootmgr", "bootnxt",
    "dumpstack.log", "dumpstack.log.tmp",
}

# Важные папки внутри папки пользователя. Саму папку удалить нельзя,
# а отдельные файлы внутри неё — можно.
USER_FOLDER_NAMES = {
    "desktop", "documents", "downloads", "pictures", "music", "videos",
    "onedrive", "appdata", "favorites", "contacts", "links", "searches",
    "saved games", "3d objects",
}


def normalize(path):
    """Приводит путь к одному виду: полный, маленькими буквами, без \\ в конце."""
    return os.path.normcase(os.path.abspath(path)).rstrip("\\")


def is_inside(path, folder):
    """Проверяет, совпадает ли path с папкой folder или лежит внутри неё."""
    return path == folder or path.startswith(folder + "\\")


def build_protected_folders():
    """Собирает папки, которые могут лежать не там, где обычно."""
    folders = []
    # Windows сама подсказывает, где лежат её папки (через "переменные среды").
    for name in ("SystemRoot",):
        value = os.environ.get(name)
        if value:
            folders.append(normalize(value))
    # Нельзя удалить сам Python и папку этой программы: иначе она сломает сама себя.
    folders.append(normalize(sys.base_prefix))
    folders.append(normalize(sys.prefix))
    if getattr(sys, "frozen", False):
        # Программа запущена как EXE: защищаем только сам файл, иначе EXE на
        # Рабочем столе запретил бы удалять всё, что лежит на Рабочем столе.
        folders.append(normalize(sys.executable))
    else:
        folders.append(normalize(os.path.dirname(os.path.abspath(__file__))))
    return folders


PROTECTED_FOLDERS = build_protected_folders()


# Насколько строго защищён путь: "hard" — не удалить никогда, "soft" — можно удалить после
# включения настройки "Разрешить удалять защищённые файлы" (и после слова УДАЛИТЬ).
HARD, SOFT = "hard", "soft"

# Папки внутри Program Files и ProgramData, которые принадлежат самой Windows. Их нельзя никогда.
SYSTEM_PROGRAM_NAMES = {
    "windowsapps", "windows defender", "windows defender advanced threat protection", "windows nt",
    "windows mail", "windows media player", "windows photo viewer", "windows portable devices",
    "windows security", "windowspowershell", "common files", "internet explorer", "microsoft",
    "microsoft.net", "dotnet", "reference assemblies", "msbuild", "modifiablewindowsapps",
    "uninstall information", "package cache", "windows",
}
PROGRAM_ROOT_NAMES = ("program files", "program files (x86)", "program files (arm)", "programdata")

# Включена ли настройка. Это список из одного значения, чтобы менять его из любой функции.
ALLOW_SOFT = [False]


def check_one_path(path):
    """Проверяет один приведённый к общему виду путь.
    Возвращает (причина, уровень) или None, если путь не защищён."""
    drive, tail = os.path.splitdrive(path)
    parts = [part for part in tail.split("\\") if part]
    soft = None   # мягкая защита запоминается, а возвращается в конце: жёсткая важнее

    if not parts:
        return "это целый диск", HARD
    if parts[0] in SYSTEM_ROOT_NAMES and parts[0] not in PROGRAM_ROOT_NAMES:
        return "это системная папка или файл Windows", HARD
    if parts[0] in PROGRAM_ROOT_NAMES:
        if len(parts) == 1:
            return "это общая папка программ Windows", HARD
        if parts[1] in SYSTEM_PROGRAM_NAMES:
            return "это часть Windows", HARD
        soft = ("это папка установленной программы или её данные", SOFT)
    if parts[0] == "users":
        if len(parts) <= 2:
            return "это папка пользователей Windows", HARD
        if len(parts) == 3 and parts[2] == "appdata":
            return "это папка AppData целиком", HARD
        if len(parts) == 3 and parts[2] in USER_FOLDER_NAMES:
            soft = ("это важная папка пользователя (внутри неё удалять можно)", SOFT)
        if len(parts) == 4 and parts[2] == "appdata":
            soft = ("это служебная папка программ", SOFT)

    for folder in PROTECTED_FOLDERS:
        if is_inside(path, folder):
            return "это системная папка, Python или сама эта программа", HARD
        if is_inside(folder, path):
            return "внутри лежит защищённая папка", HARD
    return soft


def protection_info(path):
    """Возвращает (причина, уровень) самой строгой защиты пути или None."""
    # realpath находит настоящее место файла. Так ссылка на C:\Windows
    # не сможет обмануть защиту.
    found = [info for info in (check_one_path(normalize(path)),
                               check_one_path(normalize(os.path.realpath(path)))) if info]
    if not found:
        return None
    hard = [info for info in found if info[1] == HARD]
    return hard[0] if hard else found[0]


def protection_reason(path):
    """Главная проверка. Возвращает причину, почему удалять нельзя, или None, если можно."""
    info = protection_info(path)
    if info is None:
        return None
    reason, level = info
    if level == SOFT:
        if ALLOW_SOFT[0]:
            return None   # настройка включена: можно, но с предупреждением
        return reason + " (можно разблокировать в Настройках)"
    return reason


def is_risky(path):
    """Защищённый путь, который сейчас можно удалить только из-за включённой настройки."""
    info = protection_info(path)
    return bool(info and info[1] == SOFT and ALLOW_SOFT[0])


def in_system_area(path):
    """Лежит ли папка в системной области (Windows, Program Files...). Там мы
    не ищем старые файлы и дубликаты: всё равно удалять оттуда нельзя."""
    normal = normalize(path)
    parts = [part for part in os.path.splitdrive(normal)[1].split("\\") if part]
    if parts and parts[0] in SYSTEM_ROOT_NAMES:
        return True
    return any(is_inside(normal, folder) for folder in PROTECTED_FOLDERS)


def drive_type(path):
    """Узнаёт вид диска: 3 — обычный, 2 — флешка, 4 — сетевой, 5 — DVD."""
    drive = os.path.splitdrive(os.path.abspath(path))[0]
    return ctypes.windll.kernel32.GetDriveTypeW(drive + "\\")


def has_recycle_bin(path):
    """Корзина есть только на обычных дисках. На флешках и сетевых папках её нет."""
    DRIVE_FIXED = 3
    return drive_type(path) == DRIVE_FIXED


class SHFILEOPSTRUCTW(ctypes.Structure):
    """Анкета, которую Windows просит заполнить, чтобы переместить файл в Корзину."""
    # В 32-битной Windows поля этой анкеты идут вплотную друг к другу.
    if ctypes.sizeof(ctypes.c_void_p) == 4:
        _pack_ = 1
    _fields_ = [
        ("hwnd", ctypes.c_void_p),                  # окно программы
        ("wFunc", ctypes.c_uint),                   # что сделать
        ("pFrom", ctypes.c_void_p),                 # какой файл
        ("pTo", ctypes.c_void_p),                   # куда (для удаления не нужно)
        ("fFlags", ctypes.c_ushort),                # настройки
        ("fAnyOperationsAborted", ctypes.c_int),    # сюда Windows запишет "отменено"
        ("hNameMappings", ctypes.c_void_p),
        ("lpszProgressTitle", ctypes.c_void_p),
    ]


def send_to_recycle_bin(path, window_handle):
    """Просит Windows переместить файл или папку в Корзину. Возвращает True при успехе."""
    FO_DELETE = 3
    FOF_NOCONFIRMATION = 0x0010    # своё подтверждение мы уже показали
    FOF_ALLOWUNDO = 0x0040         # ГЛАВНОЕ: разрешить восстановление, то есть Корзину
    FOF_WANTNUKEWARNING = 0x4000   # предупредить, если в Корзину не помещается

    # Windows требует, чтобы путь заканчивался двумя нулевыми символами.
    # Один добавляем сами, второй добавит create_unicode_buffer.
    path_buffer = ctypes.create_unicode_buffer(os.path.abspath(path) + "\0")

    operation = SHFILEOPSTRUCTW()
    operation.hwnd = window_handle
    operation.wFunc = FO_DELETE
    operation.pFrom = ctypes.addressof(path_buffer)
    operation.fFlags = FOF_ALLOWUNDO | FOF_NOCONFIRMATION | FOF_WANTNUKEWARNING

    ctypes.windll.shell32.SHFileOperationW(ctypes.byref(operation))
    # Самая надёжная проверка успеха: файла больше нет на старом месте.
    return not os.path.lexists(path)


# ---------------------------------------------------------------------------
# ЧАСТЬ 3. Подсчёт размеров (быстрый, в несколько потоков)
# ---------------------------------------------------------------------------

class ScanCancelled(Exception):
    """Особая "ошибка": пользователь ушёл в другое место, считать больше не надо."""


class ScanJob:
    """Задание для второго работника: что делать и что уже получилось."""

    def __init__(self, path=""):
        self.path = path
        self.cancel = threading.Event()  # флажок "стоп"
        self.files_seen = 0
        self.total = 0                   # сколько всего надо проверить (для полоски прогресса)
        self.errors = 0                  # сколько мест Windows не дала прочитать
        self.items = []                  # готовый список строк
        self.failure = None              # текст, если папку совсем нельзя открыть
        self.finished = False


# Сколько "работников" одновременно читают папки. Диск и Windows хорошо
# справляются с несколькими запросами сразу, поэтому так быстрее, чем по одной папке.
SCAN_THREADS = 16


def describe_entry(entry):
    """Узнаёт про один файл: что это такое и сколько места занимает.
    Возвращает три вещи: вид, размер и False, если Windows не дала прочитать."""
    try:
        info = entry.stat(follow_symlinks=False)
    except OSError:
        return "file", 0, False

    # Ссылки не считаем и в них не заходим, иначе одни и те же файлы
    # посчитаются дважды, а программа может ходить по кругу.
    if entry.is_symlink() or info.st_reparse_tag in (TAG_SYMLINK, TAG_JUNCTION):
        return "link", 0, True
    if info.st_file_attributes & ATTR_DIRECTORY:
        return "folder", 0, True
    # Файлы, которые лежат только в облаке, места на диске не занимают.
    if info.st_file_attributes & (ATTR_OFFLINE | ATTR_RECALL_ON_ACCESS):
        return "file", 0, True
    return "file", info.st_size, True


def run_parallel(roots, job, read_folder):
    """Общий "движок": обходит папки сразу несколькими потоками.
    read_folder(путь) читает одну папку и возвращает список вложенных папок."""
    if not roots:
        return
    tasks = queue.Queue()          # очередь папок, которые ещё надо прочитать
    lock = threading.Lock()        # замок: чтобы потоки не писали в общие числа одновременно
    all_done = threading.Event()   # сработает, когда очередь опустеет
    waiting = [len(roots)]         # сколько папок ещё не дочитано (в списке, чтобы менять из функции)
    for root in roots:
        tasks.put(root)

    def worker():
        """Один работник: берёт папку из очереди, пока есть что брать."""
        while True:
            path = tasks.get()
            if path is None:
                return
            subfolders = []
            try:
                if not job.cancel.is_set():
                    subfolders = read_folder(path)
            finally:
                with lock:
                    waiting[0] += len(subfolders) - 1   # новые папки прибавились, эта закончилась
                    if waiting[0] == 0:
                        all_done.set()
                for sub in subfolders:
                    tasks.put(sub)

    threads = [threading.Thread(target=worker, daemon=True) for _ in range(SCAN_THREADS)]
    for thread in threads:
        thread.start()
    all_done.wait()
    for _ in threads:
        tasks.put(None)  # сигнал "хватит, расходитесь"
    if job.cancel.is_set():
        raise ScanCancelled


def walk_folders(roots, job, sizes):
    """Считает размеры всех папок внутри roots. Готовые размеры записывает в словарь sizes."""
    lock = threading.Lock()
    order = []                     # папки в порядке открытия: родитель всегда раньше детей
    own = {}                       # сколько весят файлы, лежащие прямо в папке
    children = {}                  # какие папки лежат прямо внутри

    def read_folder(path):
        total = 0
        files = 0
        errors = 0
        subfolders = []
        cached_total = 0
        try:
            with os.scandir(path) as entries:
                for entry in entries:
                    kind, size, ok = describe_entry(entry)
                    if not ok:
                        errors += 1
                    if kind == "folder":
                        # Если эту папку уже считали раньше, берём ответ из памяти.
                        if entry.path in sizes:
                            cached_total += sizes[entry.path]
                        else:
                            subfolders.append(entry.path)
                    elif size or kind == "file":
                        total += size
                        files += 1
        except OSError:
            errors += 1  # например, Windows не дала доступ

        with lock:
            own[path] = total + cached_total
            children[path] = subfolders
            order.append(path)
            job.files_seen += files
            job.errors += errors
        return subfolders

    run_parallel(roots, job, read_folder)

    # Теперь складываем размеры снизу вверх: идём с конца списка, то есть сначала дети.
    totals = {}
    for path in reversed(order):
        totals[path] = own[path] + sum(totals[sub] for sub in children[path])
    sizes.update(totals)


def scan_worker(job, sizes):
    """Работа второго работника: составить список содержимого папки с размерами."""
    try:
        items = []
        folders = []
        with os.scandir(job.path) as entries:
            for entry in entries:
                kind, size, ok = describe_entry(entry)
                if not ok:
                    job.errors += 1
                elif kind == "file":
                    job.files_seen += 1
                items.append({"path": entry.path, "name": entry.name, "kind": kind, "size": size})
                if kind == "folder" and entry.path not in sizes:
                    folders.append(entry.path)

        walk_folders(folders, job, sizes)
        for item in items:
            if item["kind"] == "folder":
                item["size"] = sizes.get(item["path"], 0)
        sizes[job.path] = sum(item["size"] for item in items)
        # Сортируем от большего к меньшему.
        items.sort(key=lambda item: item["size"], reverse=True)
        job.items = items
    except ScanCancelled:
        pass
    except OSError:
        job.failure = "Windows не разрешает открыть эту папку."
    finally:
        job.finished = True


def list_drives():
    """Составляет список дисков компьютера: сколько всего, занято и свободно."""
    drives = []
    for letter in string.ascii_uppercase:
        root = f"{letter}:\\"
        # Сетевые диски и DVD пропускаем: если они не отвечают, окно бы зависало.
        if ctypes.windll.kernel32.GetDriveTypeW(root) not in (2, 3):
            continue
        try:
            usage = shutil.disk_usage(root)
        except OSError:
            continue  # диска нет или он не готов
        drives.append({
            "path": root,
            "letter": letter,
            "name": f"{root}   (свободно {format_size(usage.free)} из {format_size(usage.total)})",
            "kind": "drive",
            "size": usage.used,
            "total": usage.total,
            "free": usage.free,
            "percent": usage.used / usage.total * 100 if usage.total else 0,
        })
    return drives


def quick_places():
    """Быстрые места для вкладки "Файлы": обычные папки и игровые библиотеки Steam и Epic.
    Показываем только те, что есть на этом компьютере."""
    home = os.path.expanduser("~")
    places = [("⬇ Загрузки", os.path.join(home, "Downloads")), ("🖥 Стол", os.path.join(home, "Desktop")),
              ("📄 Документы", os.path.join(home, "Documents")), ("🎬 Видео", os.path.join(home, "Videos")),
              ("🖼 Картинки", os.path.join(home, "Pictures"))]
    for drive in list_drives():
        letter = drive["letter"]
        for relative in (r"Program Files (x86)\Steam\steamapps\common", r"Steam\steamapps\common",
                         r"SteamLibrary\steamapps\common"):
            places.append((f"🎮 Steam {letter}:", f"{letter}:\\{relative}"))
        for relative in (r"Program Files\Epic Games", r"Epic Games"):
            places.append((f"🎮 Epic {letter}:", f"{letter}:\\{relative}"))
    return [(title, path) for title, path in places if os.path.isdir(path)]


# ---------------------------------------------------------------------------
# ЧАСТЬ 4. Анализ диска: большие файлы, типы, старые файлы, дубликаты
# ---------------------------------------------------------------------------

BIG_KEEP = 300                 # сколько самых больших файлов помним
OLD_KEEP = 5000                # сколько самых больших старых файлов помним
MIN_FILE = 1024 * 1024         # файлы меньше 1 МБ для старых и дубликатов не интересны
OLD_MIN_DAYS = 180             # "старыми" считаем файлы, которые не трогали полгода и больше

# Виды файлов по расширению: название, значок и список расширений.
CATEGORIES = [
    ("Видео", "🎬", "mp4 mkv avi mov wmv flv webm m4v mpg mpeg 3gp"),
    ("Фото и картинки", "🖼", "jpg jpeg png gif bmp webp tif tiff heic raw cr2 nef psd ico svg"),
    ("Музыка", "🎵", "mp3 wav flac aac ogg m4a wma"),
    ("Документы", "📝", "pdf doc docx xls xlsx ppt pptx txt rtf odt csv md"),
    ("Архивы", "🗜", "zip rar 7z tar gz bz2 xz"),
    ("Образы дисков и виртуальные машины", "💿", "iso img vhd vhdx vmdk wim esd"),
    ("Программы и библиотеки", "⚙", "exe dll msi sys bat cab msu"),
]
EXTENSION_CATEGORY = {ext: (name, icon) for name, icon, exts in CATEGORIES for ext in exts.split()}
OTHER_CATEGORY = ("Всё остальное", "📦")


class Analysis:
    """Всё, что мы узнали о выбранном месте за один проход по файлам."""

    def __init__(self, path):
        self.path = path
        self.lock = threading.Lock()
        self.big = []              # куча (размер, путь, дата) самых больших файлов
        self.old = []              # куча самых больших старых файлов
        self.types = {}            # расширение -> [сколько файлов, сколько байт]
        self.groups = {}           # размер -> пути файлов такого размера (для дубликатов)
        self.files = 0
        self.total = 0
        self.cutoff = time.time() - OLD_MIN_DAYS * 86400

    def big_floor(self):
        """Минимальный размер, с которого файл ещё попадает в список больших."""
        return self.big[0][0] if len(self.big) >= BIG_KEEP else 0

    def forget(self, paths):
        """Забывает удалённые файлы (и всё, что было внутри удалённых папок)."""
        gone = [normalize(path) for path in paths]

        def alive(path):
            normal = normalize(path)
            return not any(is_inside(normal, folder) for folder in gone)

        self.big = [item for item in self.big if alive(item[1])]
        heapq.heapify(self.big)
        self.old = [item for item in self.old if alive(item[1])]
        heapq.heapify(self.old)
        for size in list(self.groups):
            self.groups[size] = [path for path in self.groups[size] if alive(path)]


def push_limited(heap, item, limit):
    """Кладёт item в кучу, но хранит только limit самых больших."""
    if len(heap) < limit:
        heapq.heappush(heap, item)
    elif item > heap[0]:
        heapq.heapreplace(heap, item)


def analyze_worker(job, analysis):
    """Второй работник: один раз проходит по всем файлам и собирает сведения для вкладок."""

    def read_folder(path):
        system = in_system_area(path)
        types, big, old, same_size, subfolders = {}, [], [], [], []
        files = total = 0
        floor = analysis.big_floor()
        try:
            with os.scandir(path) as entries:
                for entry in entries:
                    kind, size, ok = describe_entry(entry)
                    if kind == "folder":
                        subfolders.append(entry.path)
                        continue
                    if kind != "file":
                        continue
                    files += 1
                    total += size
                    extension = os.path.splitext(entry.name)[1].lower().lstrip(".")
                    record = types.get(extension)
                    if record:
                        record[0] += 1
                        record[1] += size
                    else:
                        types[extension] = [1, size]
                    if size > floor or size >= MIN_FILE:
                        info = entry.stat(follow_symlinks=False)   # уже в памяти, это быстро
                        if size > floor:
                            big.append((size, entry.path, info.st_mtime))
                        if size >= MIN_FILE and not system:
                            same_size.append((size, entry.path))
                            stamp = max(info.st_mtime, info.st_atime)
                            if stamp < analysis.cutoff:
                                old.append((size, entry.path, stamp))
        except OSError:
            job.errors += 1

        with analysis.lock:
            analysis.files += files
            analysis.total += total
            job.files_seen += files
            for extension, (count, size) in types.items():
                record = analysis.types.setdefault(extension, [0, 0])
                record[0] += count
                record[1] += size
            for item in big:
                push_limited(analysis.big, item, BIG_KEEP)
            for item in old:
                push_limited(analysis.old, item, OLD_KEEP)
            for size, file_path in same_size:
                analysis.groups.setdefault(size, []).append(file_path)
        return subfolders

    try:
        run_parallel([job.path], job, read_folder)
    except ScanCancelled:
        pass
    finally:
        job.finished = True


def file_fingerprint(path, job, quick):
    """"Отпечаток" файла. quick=True читает только начало и конец, это быстро.
    Полный отпечаток читает файл целиком. У одинаковых файлов отпечатки совпадают."""
    digest = hashlib.blake2b(digest_size=16)
    try:
        before = os.stat(path)
        with open(path, "rb") as file:
            if quick:
                digest.update(file.read(65536))
                if os.fstat(file.fileno()).st_size > 131072:
                    file.seek(-65536, 2)
                    digest.update(file.read(65536))
            else:
                while True:
                    if job.cancel.is_set():
                        return None
                    chunk = file.read(1 << 20)
                    if not chunk:
                        break
                    digest.update(chunk)
    except OSError:
        return None  # файл занят или пропал
    # Windows запоминает, когда файл открывали в последний раз. Мы его только прочитали,
    # поэтому возвращаем прежнее время, иначе вкладка "Старые файлы" решит, что файл свежий.
    try:
        os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))
    except OSError:
        pass
    return digest.digest()


def find_duplicates(job, groups):
    """Ищет одинаковые файлы. Сначала смотрим на одинаковый размер, потом сравниваем
    начало и конец, и только у совпавших читаем файлы целиком."""
    candidates = [(size, path) for size, paths in groups.items() if len(paths) > 1 for path in paths]
    job.total = len(candidates)
    job.files_seen = 0

    def hashed(pairs, quick):
        found = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            futures = {pool.submit(file_fingerprint, path, job, quick): (size, path) for size, path in pairs}
            for future in concurrent.futures.as_completed(futures):
                job.files_seen += 1
                if job.cancel.is_set():
                    raise ScanCancelled
                digest = future.result()
                if digest is not None:
                    size, path = futures[future]
                    found.setdefault((size, digest), []).append((size, path))
        return found

    try:
        by_start = hashed(candidates, True)
        second = [pair for pairs in by_start.values() if len(pairs) > 1 for pair in pairs]
        job.total += len(second)
        by_content = hashed(second, False)
        result = []
        for (size, _digest), pairs in by_content.items():
            if len(pairs) > 1:
                result.append({"size": size, "paths": sorted(path for _size, path in pairs)})
        result.sort(key=lambda group: group["size"] * (len(group["paths"]) - 1), reverse=True)
        job.items = result
    except ScanCancelled:
        pass
    finally:
        job.finished = True


# ---------------------------------------------------------------------------
# ЧАСТЬ 5. Установленные программы и их удаление
# ---------------------------------------------------------------------------

# Windows хранит список программ в реестре в трёх местах: для всех пользователей
# (64-битные и 32-битные программы) и только для тебя.
UNINSTALL_KEY = r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall"
REGISTRY_PLACES = [
    ("HKLM", winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_64KEY),
    ("HKLM32", winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_32KEY),
    ("HKCU", winreg.HKEY_CURRENT_USER, 0),
]

# Программы, которые нужны Windows, играм и другим программам. Их удалять нельзя,
# иначе что-нибудь перестанет запускаться.
LOCKED_NAME_PATTERN = re.compile(
    r"visual c\+\+|\.net (runtime|sdk|desktop|core|host|framework)|microsoft \.net"
    r"|webview2|directx|^windows |(?<=.)драйвер|(?<=.)driver",   # (?<=.) — слово не в начале названия
    re.IGNORECASE,
)
# Записи, которые на самом деле не программы, а обновления Windows.
UPDATE_NAME_PATTERN = re.compile(r"^(KB\d+|Security Update|Update for|Hotfix)", re.IGNORECASE)


def read_value(key, name, default=None):
    """Читает одно значение из ключа реестра. Если его нет, возвращает default."""
    try:
        return winreg.QueryValueEx(key, name)[0]
    except OSError:
        return default


def lock_reason(name, no_remove):
    """Возвращает причину, почему программу нельзя удалять отсюда, или None."""
    if no_remove:
        return "сама программа запрещает своё удаление"
    if LOCKED_NAME_PATTERN.search(name):
        return "она нужна Windows, играм и другим программам"
    return None


def list_apps():
    """Читает из реестра список установленных программ."""
    apps = {}
    for place, hive, flag in REGISTRY_PLACES:
        try:
            root = winreg.OpenKey(hive, UNINSTALL_KEY, 0, winreg.KEY_READ | flag)
        except OSError:
            continue
        with root:
            index = 0
            while True:
                try:
                    sub_name = winreg.EnumKey(root, index)
                except OSError:
                    break  # ключи закончились
                index += 1
                try:
                    with winreg.OpenKey(root, sub_name) as key:
                        app = read_app(key, f"{place}\\{sub_name}")
                except OSError:
                    continue
                if app:
                    # Одна программа может быть записана дважды; оставляем первую.
                    apps.setdefault((app["name"].lower(), app["version"]), app)
    return list(apps.values())


def read_app(key, app_id):
    """Собирает сведения об одной программе. Возвращает None, если это не программа."""
    name = read_value(key, "DisplayName")
    command = read_value(key, "UninstallString")
    if not isinstance(name, str) or not name.strip() or not isinstance(command, str) or not command.strip():
        return None
    name = name.strip()
    # Системные компоненты и обновления в список не попадают.
    if read_value(key, "SystemComponent") == 1 or UPDATE_NAME_PATTERN.match(name):
        return None
    if read_value(key, "ParentKeyName") or read_value(key, "ParentDisplayName"):
        return None
    if read_value(key, "ReleaseType") in ("Update", "Hotfix", "Security Update"):
        return None

    size_kb = read_value(key, "EstimatedSize")
    location = read_value(key, "InstallLocation")
    return {
        "id": app_id,
        "name": name,
        "version": str(read_value(key, "DisplayVersion") or ""),
        "publisher": str(read_value(key, "Publisher") or ""),
        # EstimatedSize хранится в килобайтах. Программы часто его не заполняют.
        "size": size_kb * 1024 if isinstance(size_kb, int) and size_kb > 0 else None,
        "location": location.strip().strip('"').rstrip("\\") if isinstance(location, str) else "",
        "command": command,
        "locked": lock_reason(name, read_value(key, "NoRemove") == 1),
    }


def split_command(command):
    """Делит строку удаления на программу и её параметры.
    Пример: '"C:\\A B\\unins.exe" /x' -> ('C:\\A B\\unins.exe', '/x')."""
    command = os.path.expandvars(command.strip())
    if command.startswith('"'):
        end = command.find('"', 1)
        if end == -1:
            return command[1:], ""
        return command[1:end], command[end + 1:].strip()
    position = command.lower().find(".exe")
    if position != -1:
        return command[:position + 4], command[position + 4:].strip()
    return command, ""


def start_uninstaller(command):
    """Запускает собственный деинсталлятор программы. Возвращает True, если он стартовал."""
    program, arguments = split_command(command)
    is_msi = os.path.basename(program).lower() in ("msiexec", "msiexec.exe")
    if is_msi:
        # У программ в формате MSI в реестре часто записано "/I" (изменить).
        # Для удаления нужно "/X".
        arguments = re.sub(r"/[iI]\s*(\{)", r"/X\1", arguments)
    elif not os.path.isfile(program):
        return False

    # ShellExecute — это "двойной клик" средствами Windows. Если деинсталлятору
    # нужны права администратора, Windows сама покажет своё окно с вопросом.
    shell_execute = ctypes.windll.shell32.ShellExecuteW
    shell_execute.restype = ctypes.c_void_p
    shell_execute.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_wchar_p,
                              ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_int]
    result = shell_execute(None, "open", program, arguments or None, None, 1)
    return (result or 0) > 32  # числа 32 и меньше — это коды ошибок


def can_measure(location):
    """Можно ли посчитать размер папки программы. Слишком общие папки пропускаем."""
    if not location or not os.path.isdir(location):
        return False
    parts = [part for part in os.path.splitdrive(normalize(location))[1].split("\\") if part]
    return len(parts) >= 2 and normalize(location) != normalize(os.path.expanduser("~"))


def measure_worker(job, locations, results):
    """Второй работник: считает размеры папок программ, у которых размер не записан."""
    for location in locations:
        if job.cancel.is_set():
            break
        sizes = {}
        try:
            walk_folders([location], job, sizes)
        except ScanCancelled:
            break
        results[location] = sizes.get(location, 0)
    job.finished = True


# ---------------------------------------------------------------------------
# ЧАСТЬ 6. Очистка мусора и Корзины
# ---------------------------------------------------------------------------

class SHQUERYRBINFO(ctypes.Structure):
    """Анкета, в которую Windows записывает, сколько лежит в Корзине."""
    if ctypes.sizeof(ctypes.c_void_p) == 4:
        _pack_ = 1
    _fields_ = [("cbSize", ctypes.c_ulong), ("i64Size", ctypes.c_longlong),
                ("i64NumItems", ctypes.c_longlong)]


def recycle_bin_size():
    """Сколько байт лежит в Корзине (на всех дисках)."""
    info = SHQUERYRBINFO()
    info.cbSize = ctypes.sizeof(info)
    if ctypes.windll.shell32.SHQueryRecycleBinW(None, ctypes.byref(info)) == 0:
        return info.i64Size
    return 0


def empty_recycle_bin():
    """Очищает Корзину НАСОВСЕМ. Флаги: без вопросов, без окна прогресса, без звука."""
    return ctypes.windll.shell32.SHEmptyRecycleBinW(None, None, 1 | 2 | 4) == 0


def junk_places():
    """Составляет список мест, где копится мусор. Показываем только те, что есть на этом ПК.
    Поле recent=True значит: файлы, изменённые за последние сутки, не трогаем."""
    local = os.environ.get("LOCALAPPDATA", "")
    temp = os.environ.get("TEMP", "")
    windows = os.environ.get("SystemRoot", r"C:\Windows")
    program_data = os.environ.get("ProgramData", r"C:\ProgramData")
    roaming = os.environ.get("APPDATA", "")

    def cache_dirs(base, *names):
        return [os.path.join(base, name) for name in names]

    firefox = []
    profiles = os.path.join(local, "Mozilla", "Firefox", "Profiles")
    if os.path.isdir(profiles):
        firefox = [os.path.join(profiles, name, "cache2") for name in os.listdir(profiles)]

    places = [
        ("temp", "Временные файлы", "Мусор, который оставляют программы. Файлы, изменённые сегодня, остаются.",
         [temp], True, True),
        ("wintemp", "Временные файлы Windows", "Нужны права администратора, часть файлов может остаться.",
         [os.path.join(windows, "Temp")], True, False),
        ("chrome", "Кэш Chrome", "Закрой браузер перед очисткой. Сайты один раз загрузятся чуть дольше.",
         cache_dirs(os.path.join(local, "Google", "Chrome", "User Data", "Default"),
                    "Cache", "Code Cache", "GPUCache"), False, True),
        ("edge", "Кэш Edge", "Закрой браузер перед очисткой.",
         cache_dirs(os.path.join(local, "Microsoft", "Edge", "User Data", "Default"),
                    "Cache", "Code Cache", "GPUCache"), False, True),
        ("firefox", "Кэш Firefox", "Закрой браузер перед очисткой.", firefox, False, True),
        ("shaders", "Кэш видеокарты", "Игры и программы создадут его заново.",
         [os.path.join(local, "D3DSCache")], False, True),
        ("wer", "Отчёты об ошибках Windows", "Старые отчёты о сбоях программ.",
         [os.path.join(local, "Microsoft", "Windows", "WER"),
          os.path.join(program_data, "Microsoft", "Windows", "WER")], False, True),
        ("dumps", "Дампы сбоев", "Файлы, которые программы сохраняют при аварии.",
         [os.path.join(local, "CrashDumps")], False, True),
        ("update", "Кэш обновлений Windows", "Скачанные обновления. Нужны права администратора.",
         [os.path.join(windows, "SoftwareDistribution", "Download")], False, False),
        ("yandex", "Кэш Яндекс Браузера", "Закрой браузер перед очисткой.",
         cache_dirs(os.path.join(local, "Yandex", "YandexBrowser", "User Data", "Default"),
                    "Cache", "Code Cache", "GPUCache"), False, True),
        ("brave", "Кэш Brave", "Закрой браузер перед очисткой.",
         cache_dirs(os.path.join(local, "BraveSoftware", "Brave-Browser", "User Data", "Default"),
                    "Cache", "Code Cache", "GPUCache"), False, True),
        ("opera", "Кэш Opera и Opera GX", "Закрой браузер перед очисткой.",
         cache_dirs(os.path.join(local, "Opera Software"), r"Opera Stable\Cache", r"Opera Stable\Code Cache",
                    r"Opera GX Stable\Cache", r"Opera GX Stable\Code Cache"), False, True),
        ("discord", "Кэш Discord", "Картинки и файлы из чатов. Discord загрузит их снова.",
         cache_dirs(os.path.join(roaming, "discord"), "Cache", "Code Cache", "GPUCache"), False, True),
        ("steam", "Кэш браузера Steam", "Не трогает игры. Только временные страницы магазина.",
         [os.path.join(local, "Steam", "htmlcache")], False, True),
        ("spotify", "Кэш Spotify", "Скачанные для офлайна треки Spotify загрузит заново.",
         cache_dirs(os.path.join(local, "Spotify"), "Storage", "Data"), False, True),
        ("nvidia", "Кэш драйвера NVIDIA", "Шейдеры игр. Создаются заново.",
         cache_dirs(os.path.join(local, "NVIDIA"), "DXCache", "GLCache"), False, True),
        ("inet", "Кэш интернета Windows", "Временные файлы встроенного браузера и программ.",
         [os.path.join(local, "Microsoft", "Windows", "INetCache")], False, True),
        ("dev", "Кэши pip и npm", "Для программистов: пакеты скачаются заново при необходимости.",
         [os.path.join(local, "pip", "Cache"), os.path.join(local, "npm-cache")], False, False),
    ]
    result = []
    for key, name, note, paths, recent, default in places:
        existing = [path for path in paths if path and os.path.isdir(path) and is_safe_clean_root(path)]
        if existing:
            result.append({"key": key, "name": name, "note": note, "paths": existing,
                           "recent": recent, "default": default})
    result.append({"key": "bin", "name": "Корзина", "paths": [], "recent": False, "default": False,
                   "note": "Удалённые тобой файлы. После очистки вернуть их нельзя!"})
    return result


def is_safe_clean_root(path):
    """Страховка: чистить можно только глубоко лежащую папку, не диск и не папку пользователя."""
    normal = normalize(path)
    parts = [part for part in os.path.splitdrive(normal)[1].split("\\") if part]
    if len(parts) < 2:
        return False
    return not is_inside(normalize(os.path.expanduser("~")), normal)   # папка не должна содержать твой профиль


def clean_folder(root, keep_recent, job):
    """Стирает всё содержимое папки root НАСОВСЕМ (но не саму папку).
    Ссылки пропускаем, занятые файлы остаются, а папку самой программы не трогаем."""
    if not is_safe_clean_root(root):
        return
    bundle = normalize(sys._MEIPASS) if getattr(sys, "frozen", False) else ""
    cutoff = time.time() - 86400
    try:
        entries = list(os.scandir(root))
    except OSError:
        return
    for entry in entries:
        if job.cancel.is_set():
            return
        try:
            info = entry.stat(follow_symlinks=False)
            if entry.is_symlink() or info.st_reparse_tag in (TAG_SYMLINK, TAG_JUNCTION):
                continue
            # В EXE-режиме программа распаковала свои файлы во временную папку. Их трогать нельзя.
            if bundle and is_inside(bundle, normalize(entry.path)):
                continue
            if keep_recent and info.st_mtime > cutoff:
                continue
            if entry.is_dir(follow_symlinks=False):
                shutil.rmtree(entry.path, ignore_errors=True)
            else:
                os.remove(entry.path)
        except OSError:
            pass  # файл занят другой программой — оставляем


def junk_sizes(places, job):
    """Считает, сколько места занимает мусор в каждом месте. Возвращает словарь ключ -> байты."""
    results = {}
    for place in places:
        if place["key"] == "bin":
            results["bin"] = recycle_bin_size()
            continue
        sizes = {}
        try:
            walk_folders(place["paths"], job, sizes)
        except ScanCancelled:
            return results
        results[place["key"]] = sum(sizes.get(path, 0) for path in place["paths"])
    return results


# ---------------------------------------------------------------------------
# ЧАСТЬ 7. Автозагрузка
# ---------------------------------------------------------------------------

RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
APPROVED_KEY = r"Software\Microsoft\Windows\CurrentVersion\Explorer\StartupApproved"
# Где искать автозапуск: реестр (для тебя, для всех, 32-битные) и две папки "Автозагрузка".
RUN_PLACES = [
    ("HKCU", winreg.HKEY_CURRENT_USER, 0, "Run", "только для тебя"),
    ("HKLM", winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_64KEY, "Run", "для всех пользователей"),
    ("HKLM32", winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_32KEY, "Run32", "для всех (32-бит)"),
]
LOCKED_STARTUP_PATTERN = re.compile(r"securityhealth|windows defender|windows security", re.IGNORECASE)


def startup_folders():
    return [
        (os.path.join(os.environ.get("APPDATA", ""), r"Microsoft\Windows\Start Menu\Programs\Startup"),
         "папка «Автозагрузка» (ты)"),
        (os.path.join(os.environ.get("ProgramData", ""), r"Microsoft\Windows\Start Menu\Programs\StartUp"),
         "папка «Автозагрузка» (все)"),
    ]


def startup_enabled(approved, name):
    """Включена ли запись. Windows хранит это состояние в особом ключе: первый байт
    чётный (2) — включено, нечётный (3) — отключено. Так же делает Диспетчер задач."""
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, APPROVED_KEY + "\\" + approved) as key:
            data = winreg.QueryValueEx(key, name)[0]
            return not (len(data) > 0 and data[0] & 1)
    except OSError:
        return True  # записи нет — значит, включено


def set_startup_enabled(approved, name, enabled):
    """Включает или отключает запись автозагрузки. Ничего не удаляется: можно вернуть обратно."""
    if enabled:
        data = bytes([2, 0, 0, 0]) + bytes(8)
    else:
        filetime = int((time.time() + 11644473600) * 10_000_000)   # время в формате Windows
        data = bytes([3, 0, 0, 0]) + filetime.to_bytes(8, "little")
    with winreg.CreateKeyEx(winreg.HKEY_CURRENT_USER, APPROVED_KEY + "\\" + approved, 0,
                            winreg.KEY_SET_VALUE) as key:
        winreg.SetValueEx(key, name, 0, winreg.REG_BINARY, data)


def list_startup():
    """Собирает все программы, которые запускаются вместе с Windows."""
    entries = []
    for place, hive, flag, approved, where in RUN_PLACES:
        try:
            key = winreg.OpenKey(hive, RUN_KEY, 0, winreg.KEY_READ | flag)
        except OSError:
            continue
        with key:
            index = 0
            while True:
                try:
                    name, value, _kind = winreg.EnumValue(key, index)
                except OSError:
                    break
                index += 1
                if not name:
                    continue  # запись без имени отключить нельзя: Windows не сможет её найти
                entries.append({"id": f"{place}|{name}", "name": name, "command": str(value),
                                "where": where, "approved": approved, "approved_name": name})
    for folder, where in startup_folders():
        if os.path.isdir(folder):
            for file_name in os.listdir(folder):
                if file_name.lower() != "desktop.ini":
                    entries.append({"id": f"DIR|{folder}|{file_name}", "name": os.path.splitext(file_name)[0],
                                    "command": os.path.join(folder, file_name), "where": where,
                                    "approved": "StartupFolder", "approved_name": file_name})
    for entry in entries:
        entry["enabled"] = startup_enabled(entry["approved"], entry["approved_name"])
        entry["locked"] = bool(LOCKED_STARTUP_PATTERN.search(entry["name"] + " " + entry["command"]))
    entries.sort(key=lambda entry: (not entry["enabled"], entry["name"].lower()))
    return entries


# ---------------------------------------------------------------------------
# ЧАСТЬ 8. Окно программы
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Значок программы и значок в трее (возле часов)
# ---------------------------------------------------------------------------

def icon_pixels(size):
    """Рисует значок программы: синий круг с белым кольцом диска.
    Возвращает список (красный, зелёный, синий, прозрачность) для каждой точки."""
    centre = (size - 1) / 2
    radius = size / 2
    pixels = []
    for y in range(size):
        for x in range(size):
            dx, dy = x - centre, y - centre
            dist = math.hypot(dx, dy)
            cover = max(0.0, min(1.0, radius - dist + 0.5))          # край круга чуть сглажен
            shade = y / size * 0.45                                  # книзу фон темнее
            red, green, blue = 47 + (31 - 47) * shade, 111 + (42 - 111) * shade, 228 + (68 - 228) * shade
            ring = max(0.0, min(1.0, min(dist - radius * 0.40, radius * 0.80 - dist) + 0.5))
            angle = math.atan2(dx, -dy) % (2 * math.pi)              # угол от верха по часовой
            ring *= 1.0 if angle <= 2 * math.pi * 0.72 else 0.28      # кольцо заполнено на 72%
            white = max(ring, max(0.0, min(1.0, radius * 0.17 - dist + 0.5)))   # и точка в центре
            pixels.append((red + (255 - red) * white, green + (255 - green) * white,
                           blue + (255 - blue) * white, cover))
    return pixels


def icon_png(size):
    """Значок в виде PNG-картинки (для окна и для файла .ico)."""
    raw = bytearray()
    pixels = icon_pixels(size)
    for y in range(size):
        raw.append(0)   # у каждой строки PNG первый байт — способ фильтрации (0 — без него)
        for red, green, blue, alpha in pixels[y * size:(y + 1) * size]:
            raw += bytes((round(red), round(green), round(blue), round(alpha * 255)))

    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data) & 0xFFFFFFFF)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b""))


def make_ico(path):
    """Записывает файл .ico для EXE (вызывается при сборке программы)."""
    images = [(size, icon_png(size)) for size in (16, 32, 48, 256)]
    offset = 6 + 16 * len(images)
    header, body = struct.pack("<HHH", 0, 1, len(images)), b""
    for size, data in images:
        header += struct.pack("<BBBBHHII", size % 256, size % 256, 0, 0, 1, 32, len(data), offset + len(body))
        body += data
    with open(path, "wb") as file:
        file.write(header + body)


# Сообщения Windows, которыми значок в трее общается с программой.
WM_USER, WM_NULL, WM_DESTROY, WM_CLOSE, WM_COMMAND = 0x0400, 0x0000, 0x0002, 0x0010, 0x0111
WM_LBUTTONUP, WM_LBUTTONDBLCLK, WM_RBUTTONUP, WM_CONTEXTMENU = 0x0202, 0x0203, 0x0205, 0x007B
WM_TRAY = WM_USER + 20      # так значок сообщает о кликах мышью
WM_SHOW = WM_USER + 21      # "покажи окно": так второй запуск будит первый
TRAY_CLASS = "UniToolTrayWindow"
CMD_OPEN, CMD_CLEAN, CMD_QUIT = 1, 2, 3   # пункты меню значка
TRAY_ENABLED = True

user32 = ctypes.WinDLL("user32", use_last_error=True)
shell32 = ctypes.WinDLL("shell32", use_last_error=True)
gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
WNDPROC = ctypes.WINFUNCTYPE(ctypes.c_ssize_t, wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM)


class WNDCLASSW(ctypes.Structure):
    _fields_ = [("style", wintypes.UINT), ("lpfnWndProc", WNDPROC), ("cbClsExtra", ctypes.c_int),
                ("cbWndExtra", ctypes.c_int), ("hInstance", wintypes.HANDLE), ("hIcon", wintypes.HANDLE),
                ("hCursor", wintypes.HANDLE), ("hbrBackground", wintypes.HANDLE),
                ("lpszMenuName", wintypes.LPCWSTR), ("lpszClassName", wintypes.LPCWSTR)]


class GUID(ctypes.Structure):
    _fields_ = [("Data1", ctypes.c_ulong), ("Data2", ctypes.c_ushort), ("Data3", ctypes.c_ushort),
                ("Data4", ctypes.c_ubyte * 8)]


class NOTIFYICONDATAW(ctypes.Structure):
    """Анкета, в которой мы просим Windows показать значок возле часов."""
    _fields_ = [("cbSize", wintypes.DWORD), ("hWnd", wintypes.HWND), ("uID", wintypes.UINT),
                ("uFlags", wintypes.UINT), ("uCallbackMessage", wintypes.UINT), ("hIcon", wintypes.HANDLE),
                ("szTip", ctypes.c_wchar * 128), ("dwState", wintypes.DWORD), ("dwStateMask", wintypes.DWORD),
                ("szInfo", ctypes.c_wchar * 256), ("uVersion", wintypes.UINT), ("szInfoTitle", ctypes.c_wchar * 64),
                ("dwInfoFlags", wintypes.DWORD), ("guidItem", GUID), ("hBalloonIcon", wintypes.HANDLE)]


class ICONINFO(ctypes.Structure):
    _fields_ = [("fIcon", wintypes.BOOL), ("xHotspot", wintypes.DWORD), ("yHotspot", wintypes.DWORD),
                ("hbmMask", wintypes.HANDLE), ("hbmColor", wintypes.HANDLE)]


# Говорим ctypes, какие типы принимают и возвращают функции Windows (иначе на 64 битах числа обрезаются).
user32.DefWindowProcW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
user32.DefWindowProcW.restype = ctypes.c_ssize_t
user32.CreateWindowExW.argtypes = [wintypes.DWORD, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, wintypes.HWND,
                                   wintypes.HANDLE, wintypes.HANDLE, ctypes.c_void_p]
user32.CreateWindowExW.restype = wintypes.HWND
user32.RegisterClassW.argtypes = [ctypes.POINTER(WNDCLASSW)]
user32.GetMessageW.argtypes = [ctypes.POINTER(wintypes.MSG), wintypes.HWND, wintypes.UINT, wintypes.UINT]
user32.PostMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
user32.FindWindowW.argtypes = [wintypes.LPCWSTR, wintypes.LPCWSTR]
user32.FindWindowW.restype = wintypes.HWND
user32.DestroyWindow.argtypes = [wintypes.HWND]
user32.SetForegroundWindow.argtypes = [wintypes.HWND]
user32.CreatePopupMenu.restype = wintypes.HANDLE
user32.AppendMenuW.argtypes = [wintypes.HANDLE, wintypes.UINT, ctypes.c_size_t, wintypes.LPCWSTR]
user32.TrackPopupMenu.argtypes = [wintypes.HANDLE, wintypes.UINT, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                  wintypes.HWND, ctypes.c_void_p]
user32.DestroyMenu.argtypes = [wintypes.HANDLE]
user32.CreateIconIndirect.argtypes = [ctypes.POINTER(ICONINFO)]
user32.CreateIconIndirect.restype = wintypes.HANDLE
gdi32.CreateBitmap.argtypes = [ctypes.c_int, ctypes.c_int, wintypes.UINT, wintypes.UINT, ctypes.c_void_p]
gdi32.CreateBitmap.restype = wintypes.HANDLE
kernel32.GetModuleHandleW.restype = wintypes.HANDLE
kernel32.CreateMutexW.restype = wintypes.HANDLE
shell32.Shell_NotifyIconW.argtypes = [wintypes.DWORD, ctypes.POINTER(NOTIFYICONDATAW)]


class TrayIcon:
    """Значок возле часов. Он живёт в своём потоке со своим скрытым окном, потому что Windows
    присылает клики мыши как сообщения окну. События (открыть, выйти) кладутся в очередь events,
    а главное окно забирает их оттуда."""

    def __init__(self, tooltip):
        self.tooltip = tooltip
        self.events = queue.Queue()
        self.hwnd = None
        self.ok = False                  # получилось ли показать значок
        self.menu_override = None        # для тестов: подмена выбора в меню
        self.ready = threading.Event()
        self.removed = False
        self.icon_handle = None
        self.taskbar_message = 0

    def start(self):
        if not TRAY_ENABLED:
            self.ready.set()
            return
        threading.Thread(target=self.run, daemon=True).start()
        self.ready.wait(5)
        atexit.register(self.remove)     # если программа закроется как-то иначе, значок всё равно уберётся

    def run(self):
        try:
            instance = kernel32.GetModuleHandleW(None)
            self.proc = WNDPROC(self.window_proc)   # ссылку надо хранить, иначе Python удалит функцию
            window_class = WNDCLASSW()
            window_class.lpfnWndProc = self.proc
            window_class.hInstance = instance
            window_class.lpszClassName = TRAY_CLASS
            user32.RegisterClassW(ctypes.byref(window_class))
            self.hwnd = user32.CreateWindowExW(0, TRAY_CLASS, "UniTool", 0, 0, 0, 0, 0, None, None, instance, None)
            self.taskbar_message = user32.RegisterWindowMessageW("TaskbarCreated")   # так Windows сообщает, что Проводник перезапустился
            self.ok = bool(self.hwnd) and self.add_icon()
        finally:
            self.ready.set()
        if not self.hwnd:
            return
        message = wintypes.MSG()
        while user32.GetMessageW(ctypes.byref(message), None, 0, 0) > 0:
            user32.TranslateMessage(ctypes.byref(message))
            user32.DispatchMessageW(ctypes.byref(message))

    def make_icon(self):
        """Превращает нарисованную картинку в значок Windows."""
        size = 32
        bits = bytearray()
        for red, green, blue, alpha in icon_pixels(size):
            bits += bytes((round(blue * alpha), round(green * alpha), round(red * alpha), round(alpha * 255)))
        colour = gdi32.CreateBitmap(size, size, 1, 32, bytes(bits))
        mask = gdi32.CreateBitmap(size, size, 1, 1, bytes(size * 4))
        return user32.CreateIconIndirect(ctypes.byref(ICONINFO(True, 0, 0, mask, colour)))

    def data(self, flags):
        data = NOTIFYICONDATAW()
        data.cbSize = ctypes.sizeof(NOTIFYICONDATAW)
        data.hWnd = self.hwnd
        data.uID = 1
        data.uFlags = flags
        data.uCallbackMessage = WM_TRAY
        data.hIcon = self.icon_handle
        data.szTip = self.tooltip[:127]
        return data

    def add_icon(self):
        self.icon_handle = self.icon_handle or self.make_icon()
        self.removed = False
        return bool(shell32.Shell_NotifyIconW(0, ctypes.byref(self.data(0x1 | 0x2 | 0x4))))   # NIM_ADD

    def set_tooltip(self, text):
        """Подсказка при наведении на значок."""
        if text != self.tooltip and self.ok and not self.removed:
            self.tooltip = text
            shell32.Shell_NotifyIconW(1, ctypes.byref(self.data(0x4)))   # NIM_MODIFY

    def balloon(self, title, text):
        """Всплывающее сообщение от значка."""
        if self.ok and not self.removed:
            data = self.data(0x10)   # NIF_INFO
            data.szInfoTitle = title[:63]
            data.szInfo = text[:255]
            data.dwInfoFlags = 1
            shell32.Shell_NotifyIconW(1, ctypes.byref(data))

    def remove(self):
        """Убирает значок. Вызывать обязательно перед выходом: иначе возле часов останется "призрак"."""
        if self.hwnd and not self.removed:
            self.removed = True
            shell32.Shell_NotifyIconW(2, ctypes.byref(self.data(0)))   # NIM_DELETE

    def show_menu(self):
        """Меню по правой кнопке мыши на значке."""
        if self.menu_override:
            self.command(self.menu_override())
            return
        menu = user32.CreatePopupMenu()
        user32.AppendMenuW(menu, 0, CMD_OPEN, "Открыть UniTool")
        user32.AppendMenuW(menu, 0, CMD_CLEAN, "Быстрая очистка")
        user32.AppendMenuW(menu, 0x800, 0, None)   # разделительная линия
        user32.AppendMenuW(menu, 0, CMD_QUIT, "Выход (закрыть полностью)")
        point = wintypes.POINT()
        user32.GetCursorPos(ctypes.byref(point))
        user32.SetForegroundWindow(self.hwnd)      # без этого меню не закрывается кликом мимо
        chosen = user32.TrackPopupMenu(menu, 0x0100 | 0x0002, point.x, point.y, 0, self.hwnd, None)   # вернуть номер выбранного
        user32.PostMessageW(self.hwnd, WM_NULL, 0, 0)
        user32.DestroyMenu(menu)
        self.command(chosen)

    def command(self, number):
        name = {CMD_OPEN: "open", CMD_CLEAN: "clean", CMD_QUIT: "quit"}.get(number)
        if name:
            self.events.put(name)

    def window_proc(self, hwnd, message, wparam, lparam):
        """Сюда Windows присылает сообщения скрытому окну значка."""
        try:
            if message == WM_TRAY:
                if lparam & 0xFFFF in (WM_LBUTTONUP, WM_LBUTTONDBLCLK):
                    self.events.put("open")
                elif lparam & 0xFFFF in (WM_RBUTTONUP, WM_CONTEXTMENU):
                    self.show_menu()
                return 0
            if message == WM_SHOW:
                self.events.put("open")
                return 0
            if message == WM_COMMAND:
                self.command(wparam & 0xFFFF)
                return 0
            if self.taskbar_message and message == self.taskbar_message:
                self.add_icon()   # Проводник перезапустился: рисуем значок заново
                return 0
            if message == WM_CLOSE:
                user32.DestroyWindow(hwnd)
                return 0
            if message == WM_DESTROY:
                self.remove()
                user32.PostQuitMessage(0)
                return 0
        except Exception:
            pass   # ошибка в обработчике не должна ронять программу
        return user32.DefWindowProcW(hwnd, message, wparam, lparam)

    @staticmethod
    def wake_existing():
        """Второй запуск: будим уже работающую программу (она в трее) и сразу выходим."""
        hwnd = user32.FindWindowW(TRAY_CLASS, None)
        if hwnd:
            user32.PostMessageW(hwnd, WM_SHOW, 0, 0)
        return bool(hwnd)


ICONS = {"drive": "💽", "folder": "📁", "file": "📄", "link": "🔗"}


def draw_pill(canvas, fraction, color):
    """Рисует на холсте горизонтальную полоску с круглыми краями."""
    canvas.delete("all")
    width, height = canvas.winfo_width(), canvas.winfo_height()
    if width < 8:
        return
    radius = height / 2
    middle = height / 2

    def line(x_from, x_to, line_color):
        # Толстая линия с круглыми концами выглядит как таблетка.
        x_to = max(x_to, x_from)
        canvas.create_line(x_from, middle, x_to, middle, width=height - 1,
                           capstyle="round", fill=line_color)

    line(radius, width - radius, T["TRACK"])
    if fraction > 0:
        line(radius, max(radius, (width - radius * 2) * min(fraction, 1) + radius), color)


class App:
    """Главное окно: шапка, карточки дисков и вкладки."""

    def __init__(self, root):
        self.root = root
        self.scale = root.winfo_fpixels("1i") / 96   # во сколько раз экран крупнее обычного
        self.bars = BarFactory(root, self.scale)
        self.settings = load_settings()
        self.dark = bool(self.settings.get("dark"))
        self.accent = self.settings.get("accent", "Синий")
        self.apply_palette()
        self.animations = {}       # какие анимации сейчас идут (ключ -> "жетон" текущей)
        self.tray = TrayIcon("UniTool")   # значок возле часов
        self.tray.start()
        self.tray_hint_shown = False
        # Крестик нужно подхватить сразу, ещё до сборки окна: иначе клик в первую секунду убил бы программу с ошибкой.
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.toast_label = None    # всплывающая подсказка в углу окна
        self.toast_free_at = 0     # когда освободится место для следующей подсказки
        self.banner = None         # красная полоса "защита ослаблена"
        self.health = None         # здоровье дисков: None — проверяем, False — не вышло, иначе список
        ALLOW_SOFT[0] = False      # доступ к защищённым файлам при каждом запуске выключен

        self.themed_widgets = []   # обычные (не ttk) виджеты, которые надо перекрашивать
        self.cards = {}
        self.card_letters = []

        # Общий анализ диска для вкладок "Большие", "Типы", "Старые" и "Дубликаты".
        self.analysis = None
        self.analysis_job = None
        self.analysis_labels = []
        self.analysis_combos = []
        self.targets = {}
        self.target_var = tk.StringVar()

        root.title("UniTool — что занимает место")
        height = min(int(880 * self.scale), root.winfo_screenheight() - 90)   # не выше экрана
        root.geometry(f"{int(1180 * self.scale)}x{height}")
        root.minsize(int(960 * self.scale), int(600 * self.scale))
        self.setup_style()
        self.build_interface()
        root.configure(bg=T["BG"])

        self.update_disks()
        for tab in self.tabs:
            tab.start()
        self.snapshot_history()
        self.root.after(600_000, self.history_timer)   # запоминаем свободное место каждые 10 минут
        self.root.after(1500, self.warn_low_space)
        self.load_health()
        # Значок окна и поведение крестика: окно уходит в трей (или программа закрывается совсем).
        self.window_icon = tk.PhotoImage(data=base64.b64encode(icon_png(64)))
        root.iconphoto(True, self.window_icon)
        self.root.after(200, self.poll_tray)

    # ----- Оформление -----

    def themed(self, widget, **options):
        """Красит обычный виджет цветами текущей темы и запоминает его для смены темы."""
        widget.config(**{name: T[key] for name, key in options.items()})
        self.themed_widgets.append((widget, options))
        return widget

    def setup_style(self):
        """Настраивает цвета и шрифты кнопок, вкладок и таблиц под текущую тему."""
        style = ttk.Style()
        style.theme_use("clam")   # эта тема позволяет менять цвета
        row_height = int(36 * self.scale)

        style.configure("TFrame", background=T["BG"])
        style.configure("Page.TFrame", background=T["CARD"])
        style.configure("Page.TLabel", background=T["CARD"], foreground=T["MUTED"], font=(FONT, 10))
        style.configure("PagePath.TLabel", background=T["CARD"], foreground=T["TEXT"], font=(FONT, 11, "bold"))
        style.configure("Page.TCheckbutton", background=T["CARD"], foreground=T["TEXT"], font=(FONT, 10, "bold"),
                        indicatorbackground=T["FIELD"], indicatorforeground=T["TEXT"], focuscolor=T["CARD"])
        style.map("Page.TCheckbutton", background=[("active", T["CARD"])])

        style.configure("TNotebook", background=T["BG"], borderwidth=0)
        style.configure("TNotebook.Tab", padding=(13, 9), font=(FONT, 10, "bold"),
                        background=T["TAB"], foreground=T["MUTED"], borderwidth=0)
        style.map("TNotebook.Tab", background=[("selected", T["CARD"])], foreground=[("selected", T["ACCENT"])])

        # Кнопки трёх видов: обычная, главная (синяя) и опасная (красная).
        for name, background, hover, text in (
            ("Tool", T["TOOL"], T["TOOL_HOVER"], T["TEXT"]),
            ("Accent", COLOR_BTN_ACCENT, COLOR_BTN_ACCENT_DARK, "white"),
            ("Danger", COLOR_DANGER, COLOR_DANGER_DARK, "white"),
        ):
            style.configure(f"{name}.TButton", background=background, foreground=text,
                            font=(FONT, 10, "bold"), padding=(14, 8), borderwidth=0, focuscolor=background)
            style.map(f"{name}.TButton", background=[("active", hover), ("pressed", hover)])

        style.configure("Treeview", rowheight=row_height, font=(FONT, 10), background=T["CARD"],
                        fieldbackground=T["CARD"], foreground=T["TEXT"], borderwidth=0)
        style.map("Treeview", background=[("selected", T["SELECT"])], foreground=[("selected", T["TEXT"])])
        style.configure("Treeview.Heading", font=(FONT, 10, "bold"), background=T["HEADING"],
                        foreground=T["TEXT"], relief="flat", padding=8)
        style.map("Treeview.Heading", background=[("active", T["HEADING_HOVER"])])
        style.configure("Vertical.TScrollbar", background=T["SCROLL"], troughcolor=T["CARD"],
                        borderwidth=0, arrowsize=int(14 * self.scale), arrowcolor=T["TEXT"])
        style.configure("TEntry", fieldbackground=T["FIELD"], foreground=T["TEXT"], insertcolor=T["TEXT"])
        style.configure("TCombobox", fieldbackground=T["FIELD"], background=T["TOOL"], foreground=T["TEXT"],
                        arrowcolor=T["TEXT"], selectbackground=T["FIELD"], selectforeground=T["TEXT"])
        style.map("TCombobox", fieldbackground=[("readonly", T["FIELD"])], foreground=[("readonly", T["TEXT"])])
        self.root.option_add("*TCombobox*Listbox.background", T["FIELD"])
        self.root.option_add("*TCombobox*Listbox.foreground", T["TEXT"])
        self.root.option_add("*TCombobox*Listbox.selectBackground", T["SELECT"])
        self.root.option_add("*TCombobox*Listbox.selectForeground", T["TEXT"])

    def toggle_theme(self):
        """Кнопка 🌙/☀: переключает светлую и тёмную тему и запоминает выбор."""
        self.dark = not self.dark
        self.settings["dark"] = self.dark
        save_settings(self.settings)
        self.refresh_theme()
        if self.dark:
            self.unlock("night")

    def apply_palette(self):
        """Заполняет таблицу цветов T: тема (светлая или тёмная) плюс выбранный цвет оформления."""
        T.clear()
        T.update(DARK if self.dark else LIGHT)
        set_accent_colors(self.accent, self.dark)

    def set_accent(self, name):
        """Кружок в шапке: меняет цвет оформления и запоминает выбор."""
        self.accent = name
        self.settings["accent"] = name
        save_settings(self.settings)
        self.refresh_theme()
        self.unlock("color")

    def paint_accent_dots(self):
        for name, dot in self.accent_dots.items():
            dot.config(text="⬤" if name == self.accent else "●")

    def refresh_theme(self):
        """Перекрашивает всё окно после смены темы или цвета оформления."""
        self.apply_palette()
        self.setup_style()
        self.bars.cache.clear()   # картинки-полоски нарисованы старыми цветами
        self.root.configure(bg=T["BG"])
        self.theme_button.config(text="☀  Светлая тема" if self.dark else "🌙  Тёмная тема")
        self.paint_accent_dots()
        self.paint_nav()
        alive = []
        for widget, options in self.themed_widgets:
            try:
                widget.config(**{name: T[key] for name, key in options.items()})
                alive.append((widget, options))
            except tk.TclError:
                pass   # виджет уже удалён
        self.themed_widgets = alive
        for tab in self.tabs:
            tab.restyle()
        self.paint_disks()

    # ----- Сборка окна -----

    def build_interface(self):
        """Собирает окно сверху вниз: шапка, карточки дисков, вкладки."""
        header = tk.Frame(self.root, bg=T["HEADER"])
        self.themed(header, bg="HEADER")
        header.pack(fill="x")
        self.header = header
        tk.Label(header, text="UniTool", bg="#1f2a44", fg="white",
                 font=(FONT, 20, "bold")).pack(side="left", padx=(20, 10), pady=12)
        tk.Label(header, text="что занимает место на диске", bg="#1f2a44", fg="#9fb0d6",
                 font=(FONT, 11)).pack(side="left", pady=12)
        for label in header.winfo_children():
            self.themed(label, bg="HEADER")
        self.theme_button = tk.Button(
            header, text="☀  Светлая тема" if self.dark else "🌙  Тёмная тема", command=self.toggle_theme,
            bg="#2b3858", fg="white", activebackground="#3a4a70", activeforeground="white",
            relief="flat", borderwidth=0, font=(FONT, 10, "bold"), padx=14, pady=6, cursor="hand2")
        exit_button = tk.Button(
            header, text="⏻  Выход", command=self.quit_app,
            bg="#7a2e2e", fg="white", activebackground="#a03a3a", activeforeground="white",
            relief="flat", borderwidth=0, font=(FONT, 10, "bold"), padx=14, pady=6, cursor="hand2")
        exit_button.pack(side="right", padx=(0, 20))
        self.theme_button.pack(side="right", padx=(0, 10))
        report_button = tk.Button(
            header, text="📄  Отчёт", command=self.save_report,
            bg="#2b3858", fg="white", activebackground="#3a4a70", activeforeground="white",
            relief="flat", borderwidth=0, font=(FONT, 10, "bold"), padx=14, pady=6, cursor="hand2")
        report_button.pack(side="right", padx=10)
        # Цветные кружки: выбор цвета оформления.
        dots = self.themed(tk.Frame(header), bg="HEADER")
        dots.pack(side="right", padx=(0, 6))
        self.accent_dots = {}
        for name, colors in ACCENTS.items():
            dot = self.themed(tk.Label(dots, text="●", fg=colors[1], font=(FONT, 15), cursor="hand2"), bg="HEADER")
            dot.pack(side="left", padx=2)
            dot.bind("<Button-1>", lambda event, name=name: self.set_accent(name))
            self.accent_dots[name] = dot
        self.paint_accent_dots()

        # Здесь будут карточки дисков: по одной на каждый диск.
        self.disks_frame = self.themed(tk.Frame(self.root), bg="BG")
        self.disks_frame.pack(fill="x", padx=16, pady=(14, 6))

        body = self.themed(tk.Frame(self.root), bg="BG")
        body.pack(fill="both", expand=True, padx=16, pady=(6, 16))
        # Слева меню, справа страница выбранного раздела. Все страницы лежат друг на друге,
        # а tkraise() поднимает нужную наверх.
        self.sidebar = self.themed(tk.Frame(body, width=int(200 * self.scale)), bg="BG")
        self.sidebar.pack(side="left", fill="y", padx=(0, 12))
        self.sidebar.pack_propagate(False)
        self.content = self.themed(tk.Frame(body), bg="BG")
        self.content.pack(side="left", fill="both", expand=True)
        self.content.rowconfigure(0, weight=1)
        self.content.columnconfigure(0, weight=1)

        # Разделы собраны в группы: у каждой группы свой заголовок в меню.
        groups = [
            ("ОБЗОР", [DashboardTab, MapTab, NeedSpaceTab]),
            ("ФАЙЛЫ", [FilesTab, BigFilesTab, OldFilesTab, DuplicatesTab, TypesTab, SearchTab, ChangesTab]),
            ("ОЧИСТКА", [CleanTab, AppsTab, StartupTab]),
            ("ПРОГРАММА", [AchievementsTab, SettingsTab]),
        ]
        self.tabs = []
        self.pages = []
        self.nav_captions = []
        self.nav_items = []
        self.active = 0
        for caption, classes in groups:
            heading = tk.Label(self.sidebar, text=caption, anchor="w", font=(FONT, 8, "bold"), padx=14)
            heading.pack(fill="x", pady=(10 if self.tabs else 2, 1))
            self.nav_captions.append(heading)
            for cls in classes:
                tab = cls(self)
                index = len(self.tabs)
                page = ttk.Frame(self.content, style="Page.TFrame")
                page.grid(row=0, column=0, sticky="nsew")
                tab.build(page)
                self.tabs.append(tab)
                self.pages.append(page)
                item = tk.Label(self.sidebar, text="  " + tab.title, anchor="w", font=(FONT, 10, "bold"),
                                padx=10, pady=5, cursor="hand2")
                item.pack(fill="x", pady=1)
                item.bind("<Button-1>", lambda event, index=index: self.select_tab(index))
                item.bind("<Enter>", lambda event, item=item, index=index:
                          item.config(bg=T["TOOL"]) if index != self.active else None)
                item.bind("<Leave>", lambda event: self.paint_nav())
                self.nav_items.append(item)
        self.files_tab = self.tab_of(FilesTab)
        self.select_tab(0)
        # Горячие клавиши: Ctrl+1 ... Ctrl+9 открывают первые девять разделов.
        for number in range(1, 10):
            self.root.bind(f"<Control-Key-{number}>", lambda event, index=number - 1: self.select_tab(index))

    # ----- Помощники для вкладок -----

    def make_table(self, parent, columns, first_title, first_width=260, multi=False):
        """Создаёт таблицу с полосой прокрутки. columns — список (имя, заголовок, ширина, выравнивание)."""
        frame = ttk.Frame(parent, style="Page.TFrame")
        frame.pack(fill="both", expand=True, padx=14, pady=(0, 6))
        tree = ttk.Treeview(frame, columns=[column[0] for column in columns],
                            selectmode="extended" if multi else "browse")
        tree.heading("#0", text=first_title, anchor="w")
        tree.column("#0", width=int(first_width * self.scale), stretch=False)
        for name, title, width, anchor in columns:
            tree.heading(name, text=title, anchor=anchor)
            tree.column(name, width=int(width * self.scale), anchor=anchor, stretch=(name == columns[0][0]))
        tree.tag_configure("protected", foreground=T["MUTED"])
        scrollbar = ttk.Scrollbar(frame, command=tree.yview)
        tree.configure(yscrollcommand=scrollbar.set)
        tree.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        return tree

    def toolbar(self, parent):
        bar = ttk.Frame(parent, style="Page.TFrame")
        bar.pack(fill="x", padx=14, pady=14)
        return bar

    def button(self, parent, text, style, command, side="left"):
        button = ttk.Button(parent, text=text, style=f"{style}.TButton", command=command)
        button.pack(side=side, padx=(0, 8) if side == "left" else (8, 0))
        return button

    def label(self, parent, text="", bold=False, pady=(0, 8)):
        label = ttk.Label(parent, text=text, style="PagePath.TLabel" if bold else "Page.TLabel")
        label.pack(fill="x", padx=16, pady=pady)
        return label

    def window_handle(self):
        # int(..., 16) превращает номер окна из записи вида 0x1234 в обычное число.
        return int(self.root.wm_frame(), 16)

    # ----- Карточки дисков -----

    def update_disks(self):
        """Обновляет карточки и ставит таймер, чтобы они обновлялись сами каждые 5 секунд."""
        self.paint_disks()
        self.root.after(5000, self.update_disks)

    def paint_disks(self):
        """Рисует карточки дисков: сколько занято и сколько осталось свободно."""
        drives = list_drives()
        letters = [drive["letter"] for drive in drives]
        if letters != self.card_letters:
            self.build_cards(drives)
        # Подсказка у значка в трее: сколько свободно на дисках.
        self.tray.set_tooltip("UniTool — свободно: "
                              + ", ".join(f"{d['letter']}: {format_size(d['free'])}" for d in drives))

        current = self.files_tab.current
        current_letter = os.path.splitdrive(current)[0][:1].upper() if current else ""
        for drive in drives:
            card = self.cards[drive["letter"]]
            percent = drive["percent"]
            card["free"].config(text=f"{format_size(drive['free'])} свободно")
            card["used"].config(
                text=f"занято {format_size(drive['size'])} из {format_size(drive['total'])}  ·  {percent:.0f}%")
            card["fraction"] = percent / 100
            card["color"] = disk_color(percent)
            # Рамка вокруг диска, в котором сейчас открыта папка.
            card["frame"].config(highlightbackground=T["ACCENT"] if drive["letter"] == current_letter else T["BORDER"])
            draw_pill(card["canvas"], card["fraction"], card["color"])

    def build_cards(self, drives):
        """Создаёт по карточке на каждый диск (при запуске или если подключили флешку)."""
        for child in self.disks_frame.winfo_children():
            child.destroy()
        self.cards = {}
        self.card_letters = [drive["letter"] for drive in drives]

        for index, drive in enumerate(drives):
            frame = tk.Frame(self.disks_frame, highlightthickness=2)
            self.themed(frame, bg="CARD", highlightbackground="BORDER")
            frame.grid(row=index // 3, column=index % 3, sticky="ew", padx=6, pady=4)
            self.disks_frame.columnconfigure(index % 3, weight=1, uniform="cards")

            top = self.themed(tk.Frame(frame), bg="CARD")
            top.pack(fill="x", padx=14, pady=(10, 4))
            self.themed(tk.Label(top, text=f"💽  Диск {drive['letter']}:", font=(FONT, 12, "bold")),
                        bg="CARD", fg="TEXT").pack(side="left")
            free = tk.Label(top, bg=T["CARD"], fg=COLOR_GREEN, font=(FONT, 12, "bold"))
            self.themed(free, bg="CARD")
            free.pack(side="right")

            canvas = tk.Canvas(frame, height=int(14 * self.scale), highlightthickness=0)
            self.themed(canvas, bg="CARD")
            canvas.pack(fill="x", padx=14, pady=2)
            used = self.themed(tk.Label(frame, font=(FONT, 9), anchor="w"), bg="CARD", fg="MUTED")
            used.pack(fill="x", padx=14, pady=(2, 10))

            card = {"frame": frame, "canvas": canvas, "free": free, "used": used,
                    "fraction": 0, "color": COLOR_GREEN}
            # Когда окно меняет размер, полоску надо нарисовать заново.
            canvas.bind("<Configure>", lambda event, card=card: draw_pill(card["canvas"], card["fraction"], card["color"]))
            self.cards[drive["letter"]] = card

    # ----- Анимации, подсказки и история -----

    def animate(self, key, duration, step, done=None):
        """Плавно меняет что-то за duration миллисекунд. step(p) получает p от 0 до 1
        (сначала быстро, к концу медленнее). Новая анимация с тем же key отменяет старую."""
        token = object()
        self.animations[key] = token
        start = time.time()

        def tick():
            if self.animations.get(key) is not token:
                return   # началась новая анимация, эта больше не нужна
            progress = min(1.0, (time.time() - start) * 1000 / duration)
            try:
                step(1 - (1 - progress) ** 3)
            except tk.TclError:
                return   # виджет уже удалён
            if progress < 1:
                self.root.after(16, tick)
            elif done:
                done()

        tick()

    def toast(self, text, color=None):
        """Всплывающая подсказка в правом нижнем углу: выезжает и сама исчезает.
        Если одна подсказка уже на экране, следующая ждёт своей очереди."""
        now = time.time()
        wait = max(0.0, self.toast_free_at - now)
        self.toast_free_at = now + wait + 3.4
        self.root.after(int(wait * 1000), lambda: self.show_toast(text, color))

    def show_toast(self, text, color):
        if self.toast_label is not None:
            try:
                self.toast_label.destroy()
            except tk.TclError:
                pass
        label = tk.Label(self.root, text=text, bg=color or COLOR_BTN_ACCENT, fg="white",
                         font=(FONT, 11, "bold"), padx=18, pady=10)
        label.place(relx=1.0, rely=1.0, x=-24, y=40, anchor="se")
        self.toast_label = label
        self.animate("toast", 280, lambda p: label.place_configure(y=int(40 * (1 - p)) - 24))
        self.root.after(3200, lambda: label.destroy() if label.winfo_exists() else None)

    def unlock(self, key):
        """Открывает достижение, если оно ещё не открыто."""
        done = self.settings.setdefault("achievements", [])
        if key in done:
            return
        done.append(key)
        save_settings(self.settings)
        for ach_key, icon, name, _description in ACHIEVEMENTS:
            if ach_key == key:
                self.toast(f"🏅 Достижение: {icon} {name}!", "#b8860b")
        self.tab_of(AchievementsTab).draw()

    def set_allow_protected(self, value):
        """Включает или выключает доступ к защищённым файлам. При включении сверху окна
        загорается красная полоса, и в списках появляются значки ⚠."""
        ALLOW_SOFT[0] = value
        if value:
            if self.banner is None:
                self.banner = tk.Frame(self.root, bg="#c0392b")
                tk.Label(self.banner, bg="#c0392b", fg="white", font=(FONT, 10, "bold"),
                         text="⚠  Защита файлов ослаблена: можно удалять важные папки. Будь очень осторожен!"
                         ).pack(side="left", padx=20, pady=8)
                tk.Button(self.banner, text="Выключить", command=lambda: self.set_allow_protected(False),
                          bg="#8e2a20", fg="white", activebackground="#6f2018", activeforeground="white",
                          relief="flat", borderwidth=0, font=(FONT, 9, "bold"), padx=12, pady=3,
                          cursor="hand2").pack(side="right", padx=20)
            self.banner.pack(fill="x", after=self.header)
        elif self.banner is not None:
            self.banner.pack_forget()
        self.tab_of(SettingsTab).sync()
        for tab in self.tabs:
            tab.restyle()   # перерисовать списки: значки 🔒 и ⚠ поменяются

    def add_freed(self, size):
        """Считает, сколько места ты освободил всего (нужно для достижения «Гигабайт свободы»)."""
        if size <= 0:
            return
        self.settings["freed"] = self.settings.get("freed", 0) + size
        save_settings(self.settings)
        if self.settings["freed"] >= 1 << 30:
            self.unlock("gb1")

    def snapshot_history(self, force=False):
        """Запоминает, сколько сейчас свободно на каждом диске (для графика на главной)."""
        now = time.time()
        history = self.settings.setdefault("history", {})
        for drive in list_drives():
            points = history.setdefault(drive["letter"] + ":", [])
            if force or not points or now - points[-1][0] > 600:
                points.append([int(now), drive["free"]])
                del points[:-300]   # хранить не больше 300 точек на диск
        save_settings(self.settings)

    def load_health(self):
        """Спрашивает у Windows про здоровье дисков. Это занимает пару секунд, поэтому делаем в фоне.
        Потом повторяем раз в 10 минут."""
        answer = []
        threading.Thread(target=lambda: answer.append(read_disk_health()), daemon=True).start()

        def check():
            if not answer:
                self.root.after(300, check)
                return
            self.health = answer[0] if answer[0] is not None else False
            self.tab_of(DashboardTab).draw_health()

        check()
        self.root.after(600_000, self.load_health)

    def warn_low_space(self):
        """При запуске предупреждает о дисках, на которых осталось меньше 10%."""
        for drive in list_drives():
            if drive["total"] and drive["free"] / drive["total"] < 0.10:
                self.toast(f"⚠ На диске {drive['letter']}: осталось меньше 10% места", COLOR_ORANGE)

    def history_timer(self):
        self.snapshot_history()
        self.root.after(600_000, self.history_timer)

    # ----- Трей: свернуть, открыть, выйти совсем -----

    def on_close(self):
        """Крестик окна: убрать окно в трей. Если трей не работает или настройка выключена, выходим совсем."""
        if self.settings.get("close_to_tray", True) and self.tray.ok:
            self.hide_to_tray()
        else:
            self.quit_app()

    def hide_to_tray(self):
        self.root.withdraw()
        if not self.tray_hint_shown:
            self.tray_hint_shown = True
            self.tray.balloon("UniTool работает в трее",
                              "Нажми на значок возле часов, чтобы открыть окно. "
                              "Правая кнопка → «Выход» закрывает программу полностью.")

    def show_window(self):
        """Достаёт окно из трея и выводит его поверх остальных."""
        self.root.deiconify()
        self.root.state("normal")
        self.root.lift()
        self.root.attributes("-topmost", True)    # на мгновение "поверх всех", чтобы Windows не спрятала окно
        self.root.after(200, lambda: self.root.attributes("-topmost", False))
        self.root.focus_force()

    def poll_tray(self):
        """Раз в 200 миллисекунд смотрит, что нажали в меню значка."""
        try:
            while True:
                event = self.tray.events.get_nowait()
                if event == "open":
                    self.show_window()
                elif event == "clean":
                    self.show_window()
                    self.show_tab(CleanTab)
                elif event == "quit":
                    self.quit_app()
                    return
        except queue.Empty:
            pass
        self.root.after(200, self.poll_tray)

    def quit_app(self):
        """Полный выход: убираем значок, закрываем окно и завершаем процесс, чтобы ничего не осталось
        ни в трее, ни в Диспетчере задач."""
        if getattr(self, "tabs", None) and self.tab_of(CleanTab).busy:   # (окно могли закрыть, пока оно ещё собиралось)
            self.show_window()
            if not messagebox.askyesno("Идёт очистка", "Сейчас идёт очистка. Выйти, не дожидаясь конца?",
                                       icon="warning", default="no"):
                return
        save_settings(self.settings)
        self.tray.remove()
        try:
            self.root.destroy()
        except tk.TclError:
            pass
        os._exit(0)   # жёсткое завершение: не оставляет фоновых потоков и процессов

    # ----- Меню слева -----

    def tab_of(self, cls):
        """Находит вкладку по её классу."""
        return next(tab for tab in self.tabs if isinstance(tab, cls))

    def select_tab(self, index):
        """Показывает выбранный раздел."""
        self.active = index
        self.pages[index].tkraise()
        self.paint_nav()
        self.tabs[index].on_show()

    def show_tab(self, cls):
        self.select_tab(self.tabs.index(self.tab_of(cls)))

    def paint_nav(self):
        """Красит меню слева: выбранный раздел выделен."""
        for heading in self.nav_captions:
            heading.config(bg=T["BG"], fg=T["MUTED"])
        for index, item in enumerate(self.nav_items):
            if index == self.active:
                item.config(bg=T["CARD"], fg=T["ACCENT"])
            else:
                item.config(bg=T["BG"], fg=T["TEXT"])

    # ----- Меню правой кнопки и буфер обмена -----

    def copy_text(self, text):
        self.root.clipboard_clear()
        self.root.clipboard_append(text)

    def attach_menu(self, tree, get_paths, delete_command):
        """Меню по правой кнопке мыши: Проводник, копирование пути, удаление."""
        menu = tk.Menu(tree, tearoff=0, font=(FONT, 10))

        def popup(event):
            row = tree.identify_row(event.y)
            if row and row not in tree.selection():
                tree.selection_set(row)
            paths = get_paths()
            if not paths:
                return
            menu.config(bg=T["CARD"], fg=T["TEXT"], activebackground=T["SELECT"], activeforeground=T["TEXT"])
            menu.delete(0, "end")
            menu.add_command(label="📂  Показать в Проводнике", command=lambda: reveal_in_explorer(paths[0]))
            menu.add_command(label="📋  Копировать путь", command=lambda: self.copy_text("\n".join(paths)))
            menu.add_separator()
            menu.add_command(label="🗑  Удалить в Корзину", command=delete_command)
            menu.tk_popup(event.x_root, event.y_root)

        tree.bind("<Button-3>", popup)

    # ----- Отчёт -----

    def build_report(self):
        """Собирает отчёт в виде веб-страницы: диски, мусор, большие файлы, типы, дубликаты."""
        esc = html.escape

        def bar(percent, color):
            return f'<div class="bar"><div style="width:{max(0, min(100, percent)):.1f}%;background:{color}"></div></div>'

        sections = []
        rows = "".join(
            f"<tr><td>Диск {d['letter']}:</td><td>{bar(d['percent'], disk_color(d['percent']))}</td>"
            f"<td>свободно {format_size(d['free'])} из {format_size(d['total'])}</td></tr>" for d in list_drives())
        sections.append(f"<h2>Диски</h2><table>{rows}</table>")

        clean = self.tab_of(CleanTab)
        if clean.sizes:
            biggest = max(clean.sizes.values(), default=0) or 1
            rows = "".join(
                f"<tr><td>{esc(p['name'])}</td><td>{bar(clean.sizes.get(p['key'], 0) / biggest * 100, '#e8912a')}</td>"
                f"<td>{format_size(clean.sizes.get(p['key'], 0))}</td></tr>" for p in clean.places)
            sections.append(f"<h2>Мусор, который можно убрать</h2><table>{rows}</table>")

        analysis = self.analysis
        if analysis:
            sections.append(f"<p class='muted'>Анализ места: {esc(analysis.path)} — {analysis.files:,} файлов, "
                            f"{format_size(analysis.total)}</p>".replace(",", " "))
            groups = {}
            for extension, (_count, size) in analysis.types.items():
                name = EXTENSION_CATEGORY.get(extension, OTHER_CATEGORY)[0]
                groups[name] = groups.get(name, 0) + size
            total = analysis.total or 1
            rows = "".join(
                f"<tr><td>{esc(name)}</td><td>{bar(size / total * 100, '#2f7de1')}</td><td>{format_size(size)}</td></tr>"
                for name, size in sorted(groups.items(), key=lambda pair: pair[1], reverse=True))
            sections.append(f"<h2>Что занимает место (по типам)</h2><table>{rows}</table>")
            big = sorted(analysis.big, reverse=True)[:15]
            rows = "".join(f"<tr><td>{format_size(size)}</td><td>{esc(path)}</td><td>{format_date(stamp)}</td></tr>"
                           for size, path, stamp in big)
            sections.append(f"<h2>15 самых больших файлов</h2><table>{rows}</table>")

        groups = self.tab_of(DuplicatesTab).groups
        if groups:
            wasted = sum(g["size"] * (len(g["paths"]) - 1) for g in groups)
            rows = "".join(f"<tr><td>{format_size(g['size'] * (len(g['paths']) - 1))}</td>"
                           f"<td>{len(g['paths'])} копий: {esc(g['paths'][0])}</td></tr>" for g in groups[:15])
            sections.append(f"<h2>Дубликаты</h2><p class='muted'>Лишние копии занимают {format_size(wasted)}</p>"
                            f"<table>{rows}</table>")

        style = ("body{font-family:Segoe UI,Arial,sans-serif;max-width:900px;margin:30px auto;padding:0 16px;"
                 "color:#1c2333;background:#f3f5fa}h1{margin-bottom:0}h2{margin-top:32px}.muted{color:#6b7487}"
                 "table{width:100%;border-collapse:collapse;background:#fff;border-radius:8px}"
                 "td{padding:9px 12px;border-bottom:1px solid #e3e8f2;font-size:14px}"
                 ".bar{background:#e3e8f2;border-radius:6px;height:12px;min-width:160px}"
                 ".bar div{height:12px;border-radius:6px}")
        return ("<!doctype html><html lang='ru'><head><meta charset='utf-8'><title>Отчёт UniTool</title>"
                f"<style>{style}</style></head><body><h1>Отчёт UniTool</h1>"
                f"<p class='muted'>{time.strftime('%d.%m.%Y %H:%M')}</p>{''.join(sections)}</body></html>")

    def save_report(self):
        """Кнопка "Отчёт": сохраняет отчёт в файл и открывает его в браузере."""
        path = filedialog.asksaveasfilename(
            title="Куда сохранить отчёт?", defaultextension=".html", filetypes=[("Веб-страница", "*.html")],
            initialfile="UniTool_otchet.html", initialdir=os.path.join(os.path.expanduser("~"), "Desktop"))
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as file:
                file.write(self.build_report())
            os.startfile(path)
            self.unlock("report")
        except OSError:
            messagebox.showerror("Не получилось", "Не удалось сохранить отчёт в это место.")

    # ----- Общее удаление в Корзину -----

    def delete_to_bin(self, entries):
        """Удаляет файлы и папки в Корзину. entries — список (путь, размер).
        Все проверки и вопрос пользователю — здесь. Возвращает список удалённых путей."""
        if not entries:
            messagebox.showinfo("Ничего не выбрано", "Сначала выбери файлы в списке.")
            return []

        # Проверка 1: защита системных папок.
        for path, _size in entries:
            reason = protection_reason(path)
            if reason:
                messagebox.showwarning("Защита", f"Это удалять нельзя:\n{path}\n\nПричина: {reason}.")
                return []
        # Проверка 2: на диске должна быть Корзина.
        for path, _size in entries:
            if not has_recycle_bin(path):
                messagebox.showwarning(
                    "Нет Корзины",
                    f"На этом диске нет Корзины (например, это флешка):\n{path}\n\n"
                    "Файл стёрся бы навсегда, поэтому программа его не удаляет.")
                return []

        # Подтверждение. default="no" — случайное нажатие Enter ничего не удалит.
        total = sum(size for _path, size in entries)
        if len(entries) == 1:
            question = f"Переместить в Корзину?\n\n{entries[0][0]}\nРазмер: {format_size(total)}"
        else:
            names = "\n".join(os.path.basename(path) for path, _size in entries[:8])
            more = f"\n… и ещё {len(entries) - 8}" if len(entries) > 8 else ""
            question = f"Переместить в Корзину {len(entries)} шт.?\n\n{names}{more}\n\nОбщий размер: {format_size(total)}"
        question += "\n\nЕсли это нужно какой-то программе, она может перестать работать.\nВернуть можно из Корзины."
        risky = [path for path, _size in entries if is_risky(path)]
        if risky:
            # Защищённые вещи: вместо простого "Да" нужно написать слово. Так случайно не получится.
            names = "\n".join(risky[:6]) + (f"\n… и ещё {len(risky) - 6}" if len(risky) > 6 else "")
            answer = simpledialog.askstring(
                "⚠ Опасное удаление",
                f"Ты удаляешь ЗАЩИЩЁННЫЕ вещи:\n\n{names}\n\nЭто может сломать программы или Windows. "
                "Из Корзины их можно вернуть, но если что-то перестанет работать, исправлять будет сложно.\n\n"
                "Чтобы продолжить, напиши слово УДАЛИТЬ:", parent=self.root)
            if (answer or "").strip().upper() != "УДАЛИТЬ":
                messagebox.showinfo("Отмена", "Ничего не удалено.")
                return []
        elif not messagebox.askyesno("Удалить в Корзину?", question, icon="warning", default="no"):
            return []

        deleted = [path for path, _size in entries if send_to_recycle_bin(path, self.window_handle())]
        if len(deleted) < len(entries):
            messagebox.showerror(
                "Не получилось",
                f"Не удалось удалить: {len(entries) - len(deleted)} шт. Возможно, файл открыт в другой "
                "программе, или удаление было отменено.")
        if deleted:
            sizes = dict(entries)
            freed = sum(sizes[path] for path in deleted)
            self.after_delete(deleted)
            self.toast(f"🗑 В Корзине: {len(deleted)} шт., {format_size(freed)}")
            self.add_freed(freed)
            self.unlock("first_delete")
        return deleted

    def after_delete(self, paths):
        """После удаления: забываем файлы в анализе и обновляем вкладки и карточки дисков."""
        if self.analysis:
            self.analysis.forget(paths)
        for tab in self.tabs:
            tab.on_deleted(paths)
        self.paint_disks()

    # ----- Общий анализ диска -----

    def build_analysis_bar(self, parent):
        """Панель "Где искать" с кнопкой анализа. Одинаковая на четырёх вкладках."""
        bar = self.toolbar(parent)
        ttk.Label(bar, text="Где искать:", style="Page.TLabel").pack(side="left", padx=(0, 8))
        if not self.targets:
            self.make_targets()
        combo = ttk.Combobox(bar, textvariable=self.target_var, values=list(self.targets),
                             state="readonly", width=30, font=(FONT, 10))
        combo.pack(side="left", padx=(0, 8))
        self.analysis_combos.append(combo)
        self.button(bar, "🔍  Проанализировать", "Accent", self.start_analysis)
        self.button(bar, "📂  Другая папка…", "Tool", self.pick_folder)
        label = ttk.Label(bar, style="Page.TLabel")
        label.pack(side="left", padx=8)
        self.analysis_labels.append(label)
        self.set_analysis_text(self.analysis_labels[0].cget("text") if len(self.analysis_labels) > 1 else
                               "Выбери место и нажми «Проанализировать».")

    def make_targets(self):
        home = os.path.expanduser("~")
        self.targets = {"Моя папка пользователя": home}
        downloads = os.path.join(home, "Downloads")
        if os.path.isdir(downloads):
            self.targets["Загрузки"] = downloads
        for drive in list_drives():
            self.targets[f"Весь диск {drive['letter']}:"] = drive["path"]
        self.target_var.set("Моя папка пользователя")

    def pick_folder(self):
        folder = filedialog.askdirectory(title="Какую папку проанализировать?")
        if folder:
            folder = os.path.normpath(folder)
            self.targets[f"📂 {folder}"] = folder
            for combo in self.analysis_combos:
                combo["values"] = list(self.targets)
            self.target_var.set(f"📂 {folder}")
            self.start_analysis()

    def set_analysis_text(self, text):
        for label in self.analysis_labels:
            label.config(text=text)

    def start_analysis(self):
        """Запускает один общий проход по файлам выбранного места."""
        path = self.targets.get(self.target_var.get())
        if not path:
            return
        if self.analysis_job:
            self.analysis_job.cancel.set()
        for tab in self.tabs:
            tab.on_analysis_start()
        analysis = Analysis(path)
        job = ScanJob(path)
        job.analysis = analysis
        self.analysis_job = job
        threading.Thread(target=analyze_worker, args=(job, analysis), daemon=True).start()
        self.check_analysis(job)

    def check_analysis(self, job):
        if job is not self.analysis_job:
            return  # запустили новый анализ
        if not job.finished:
            self.set_analysis_text(f"Ищу…  просмотрено файлов: {job.files_seen:,}".replace(",", " "))
            self.root.after(150, self.check_analysis, job)
            return
        self.analysis_job = None
        self.analysis = job.analysis
        self.set_analysis_text(f"Готово: {self.analysis.files:,} файлов, {format_size(self.analysis.total)}"
                               .replace(",", " ") + f"  ·  {job.path}")
        for tab in self.tabs:
            tab.on_analysis_done()
        self.toast(f"🔍 Анализ готов: {self.analysis.files:,} файлов".replace(",", " "))
        self.unlock("first_scan")


# ---------------------------------------------------------------------------
# Вкладки. У каждой одинаковый набор методов (даже пустых), чтобы окно могло
# вызывать их не задумываясь, какая это вкладка.
# ---------------------------------------------------------------------------

class Tab:
    title = ""

    def __init__(self, app):
        self.app = app
        self.root = app.root

    def build(self, parent):
        self.parent = parent

    def start(self):
        """Вызывается один раз, когда всё окно собрано."""

    def on_show(self):
        """Вызывается, когда вкладку открыли."""

    def restyle(self):
        """Вызывается после смены темы."""

    def on_analysis_start(self):
        pass

    def on_analysis_done(self):
        pass

    def on_deleted(self, paths):
        pass


class FilesTab(Tab):
    """Вкладка "Файлы и папки": что занимает место, вход в папки двойным кликом."""
    title = "📁 Файлы"

    def __init__(self, app):
        super().__init__(app)
        self.current = None   # открытая папка; None значит "список дисков"
        self.job = None       # задание, которое считается прямо сейчас
        self.items = []       # все строки текущей папки
        self.rows = {}        # какой строке списка какие данные соответствуют
        self.sizes = {}       # память: размеры уже посчитанных папок

    def build(self, parent):
        app = self.app
        toolbar = app.toolbar(parent)
        app.button(toolbar, "⬆  Наверх", "Tool", self.go_up)
        app.button(toolbar, "🔄  Обновить", "Tool", self.refresh)
        app.button(toolbar, "🗑  Удалить в Корзину", "Danger", self.delete_selected)
        app.button(toolbar, "📂  В Проводнике", "Tool", self.reveal)
        app.button(toolbar, "♻  Открыть Корзину", "Tool", lambda: os.startfile("shell:RecycleBinFolder"), side="right")

        # Быстрые места: одна кнопка, и ты уже в нужной папке.
        quick = ttk.Frame(parent, style="Page.TFrame")
        quick.pack(fill="x", padx=14, pady=(0, 8))
        ttk.Label(quick, text="Быстро:", style="Page.TLabel").pack(side="left", padx=(0, 8))
        for title, path in quick_places():
            app.button(quick, title, "Tool", lambda path=path: self.open_folder(path))

        self.path_label = app.label(parent, bold=True)
        self.tree = app.make_table(parent, [("name", "Имя", 420, "w"), ("size", "Размер", 120, "e")],
                                   "Доля от папки")
        app.attach_menu(self.tree, lambda: [self.selected_item()["path"]]
                        if self.selected_item() and self.selected_item()["kind"] != "drive" else [],
                        self.delete_selected)
        self.status = app.label(parent, pady=(2, 12))

        self.tree.bind("<Double-1>", self.on_double_click)
        self.tree.bind("<Return>", lambda event: self.open_selected())
        self.tree.bind("<BackSpace>", lambda event: self.go_up())
        self.tree.bind("<Delete>", lambda event: self.delete_selected())

    def start(self):
        self.show_drives()

    def restyle(self):
        self.tree.tag_configure("protected", foreground=T["MUTED"])
        self.draw_list()

    # ----- Переходы по папкам -----

    def show_drives(self):
        """Показывает первый экран со списком дисков."""
        self.stop_scan()
        self.current = None
        self.items = sorted(list_drives(), key=lambda drive: drive["size"], reverse=True)
        self.path_label.config(text="Этот компьютер")
        self.status.config(text="Дважды щёлкни по диску, чтобы посчитать, что на нём лежит.")
        self.draw_list()

    def open_folder(self, path):
        """Открывает папку и запускает подсчёт во втором работнике."""
        self.stop_scan()
        self.current = path
        self.items = []
        self.draw_list()
        self.path_label.config(text=path)

        self.job = ScanJob(path)
        # daemon=True значит: при закрытии окна работник тоже завершится.
        threading.Thread(target=scan_worker, args=(self.job, self.sizes), daemon=True).start()
        self.check_job(self.job)

    def stop_scan(self):
        """Поднимает флажок "стоп" для текущего подсчёта."""
        if self.job:
            self.job.cancel.set()
            self.job = None

    def check_job(self, job):
        """Каждые 100 миллисекунд смотрит, как идут дела у второго работника."""
        if job is not self.job:
            return  # пользователь уже ушёл в другую папку
        if not job.finished:
            self.status.config(text=f"Считаю…  просмотрено файлов: {job.files_seen:,}".replace(",", " "))
            self.root.after(100, self.check_job, job)
            return

        self.job = None
        self.items = job.items
        self.draw_list()
        if job.failure:
            self.status.config(text=job.failure)
        else:
            self.show_summary(job.errors)
        self.app.paint_disks()

    def show_summary(self, errors=0):
        """Пишет внизу итог по открытой папке."""
        text = f"Всего в папке: {format_size(sum(item['size'] for item in self.items))}"
        if len(self.items) > MAX_ROWS:
            text += f"  •  показаны {MAX_ROWS} самых больших из {len(self.items)}"
        if errors:
            text += f"  •  не удалось прочитать мест: {errors} (реальный размер может быть больше)"
        self.status.config(text=text)

    def go_up(self):
        """Кнопка "Наверх": на одну папку выше, а с диска — к списку дисков."""
        if self.current is None:
            return
        parent = os.path.dirname(self.current)
        if parent == self.current:
            self.show_drives()
        else:
            self.open_folder(parent)

    def refresh(self):
        """Кнопка "Обновить": забываем старые размеры и считаем заново."""
        self.sizes.clear()
        if self.current is None:
            self.show_drives()
        else:
            self.open_folder(self.current)
        self.app.paint_disks()

    def on_double_click(self, event):
        """Двойной клик. Проверяем, что щёлкнули именно по строке, а не по заголовку."""
        if self.tree.identify_row(event.y):
            self.open_selected()

    def open_selected(self):
        """Заходит в выбранную папку или диск. Файлы не открывает."""
        item = self.selected_item()
        if item and item["kind"] in ("drive", "folder"):
            self.open_folder(item["path"])

    def reveal(self):
        item = self.selected_item()
        if item:
            reveal_in_explorer(item["path"])

    # ----- Рисование списка -----

    def selected_item(self):
        """Возвращает данные выбранной строки или None, если ничего не выбрано."""
        selection = self.tree.selection()
        return self.rows.get(selection[0]) if selection else None

    def draw_list(self):
        """Очищает таблицу и заполняет её строками из self.items."""
        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        total = sum(item["size"] for item in self.items)

        for item in self.items[:MAX_ROWS]:
            # У дисков процент свой (занято от объёма), у остальных — доля в папке.
            is_drive = item["kind"] == "drive"
            percent = item["percent"] if is_drive else (item["size"] / total * 100 if total else 0)
            locked = not is_drive and protection_reason(item["path"]) is not None
            color = T["MUTED"] if locked else (disk_color(percent) if is_drive else share_color(percent))
            risky = not is_drive and is_risky(item["path"])
            name = f"{ICONS[item['kind']]}  {item['name']}" + ("   🔒" if locked else "   ⚠" if risky else "")
            row = self.tree.insert(
                "", "end", text=f" {percent:.1f}%", image=self.app.bars.get(percent, color),
                values=(name, format_size(item["size"])), tags=("protected",) if locked else (),
            )
            self.rows[row] = item

    # ----- Удаление -----

    def delete_selected(self):
        """Кнопка "Удалить": проверки и отправка в Корзину."""
        if self.job:
            messagebox.showinfo("Подожди", "Сначала дождись конца подсчёта.")
            return
        item = self.selected_item()
        if item is None:
            messagebox.showinfo("Ничего не выбрано", "Сначала щёлкни по файлу или папке в списке.")
            return
        if item["kind"] == "drive":
            messagebox.showwarning("Нельзя удалить", "Диск удалить нельзя.")
            return
        if item["kind"] == "link":
            messagebox.showwarning("Нельзя удалить", "Это ссылка на другое место. Такие строки программа не удаляет.")
            return
        if self.app.delete_to_bin([(item["path"], item["size"])]):
            self.status.config(text=self.status.cget("text") +
                               "  •  Лежит в Корзине: место освободится, когда очистишь Корзину")

    def on_deleted(self, paths):
        """Убирает удалённое из списка и уменьшает размеры папок выше по дереву."""
        gone = {normalize(path) for path in paths}
        for item in list(self.items):
            if normalize(item["path"]) in gone:
                self.items.remove(item)
                self.sizes.pop(item["path"], None)
                folder = os.path.dirname(item["path"])
                while folder in self.sizes:
                    self.sizes[folder] -= item["size"]
                    parent = os.path.dirname(folder)
                    if parent == folder:
                        break
                    folder = parent
        self.draw_list()
        self.show_summary()


class AppsTab(Tab):
    """Вкладка "Приложения": список программ и их удаление собственными деинсталляторами."""
    title = "📦 Приложения"

    def __init__(self, app):
        super().__init__(app)
        self.apps = []            # все найденные программы
        self.rows = {}            # какой строке какая программа
        self.measured = {}        # память: размеры папок программ, посчитанные нами
        self.measure_job = None   # задание по подсчёту размеров программ
        self.measure_results = {}
        self.watch = None         # (id программы, крайнее время): ждём, когда она исчезнет
        self.sort = ("size", True)   # по какому столбцу отсортировано и по убыванию ли

    def build(self, parent):
        app = self.app
        toolbar = app.toolbar(parent)
        app.button(toolbar, "🗑  Удалить программу", "Danger", self.uninstall_selected)
        app.button(toolbar, "🔄  Обновить список", "Tool", self.reload_apps)

        # Поиск: пишешь буквы — в списке остаются подходящие программы.
        self.search_var = tk.StringVar()
        self.search_var.trace_add("write", lambda *args: self.draw())
        ttk.Entry(toolbar, textvariable=self.search_var, width=28, font=(FONT, 10)).pack(side="right")
        ttk.Label(toolbar, text="🔍 Поиск:", style="Page.TLabel").pack(side="right", padx=(0, 8))

        app.label(parent, "Установленные программы (самые большие сверху)", bold=True)
        self.tree = app.make_table(
            parent, [("name", "Программа", 380, "w"), ("publisher", "Издатель", 220, "w"),
                     ("version", "Версия", 110, "w")], "Размер")
        for column, key in (("#0", "size"), ("name", "name"), ("publisher", "publisher"), ("version", "version")):
            self.tree.heading(column, command=lambda key=key: self.sort_by(key))
        self.status = app.label(parent, pady=(2, 12))
        self.tree.bind("<Double-1>", lambda event: self.uninstall_selected() if self.tree.identify_row(event.y) else None)
        self.tree.bind("<Delete>", lambda event: self.uninstall_selected())

    def start(self):
        self.reload_apps()

    def on_show(self):
        if self.apps:
            self.reload_apps()  # вдруг что-то поставили или удалили

    def restyle(self):
        self.tree.tag_configure("protected", foreground=T["MUTED"])
        self.draw()

    def effective_size(self, app):
        """Размер программы: записанный в реестре или посчитанный нами. None — не известен."""
        return app["size"] or self.measured.get(app["location"]) or None

    def reload_apps(self):
        """Читает список программ заново и запускает подсчёт размеров там, где их нет."""
        self.apps = list_apps()
        if self.measure_job:
            self.measure_job.cancel.set()
        todo = sorted({app["location"] for app in self.apps
                       if not app["size"] and app["location"] not in self.measured and can_measure(app["location"])})
        self.measure_job = None
        if todo:
            job = ScanJob()
            self.measure_job = job
            self.measure_results = {}
            threading.Thread(target=measure_worker, args=(job, todo, self.measure_results), daemon=True).start()
            self.check_measure(job, 0)
        self.draw()

    def check_measure(self, job, known):
        """Пока второй работник считает размеры, периодически обновляем список."""
        if job is not self.measure_job:
            return
        self.measured.update(self.measure_results)
        if job.finished:
            self.measure_job = None
            self.draw()
            return
        if len(self.measure_results) != known:
            self.draw()
        self.root.after(700, self.check_measure, job, len(self.measure_results))

    def selected_app(self):
        selection = self.tree.selection()
        return self.rows.get(selection[0]) if selection else None

    def sort_by(self, key):
        """Клик по заголовку столбца: сортировка (повторный клик — в обратную сторону)."""
        if self.sort[0] == key:
            self.sort = (key, not self.sort[1])
        else:
            self.sort = (key, key == "size")
        self.draw()

    def draw(self):
        """Заполняет таблицу программ: самые большие сверху, с полосками размера."""
        selected = self.selected_app()
        selected_id = selected["id"] if selected else None

        query = self.search_var.get().strip().lower()
        shown = [app for app in self.apps if query in app["name"].lower() or query in app["publisher"].lower()]
        key, reverse = self.sort
        keys = {"size": lambda app: self.effective_size(app) or 0, "name": lambda app: app["name"].lower(),
                "publisher": lambda app: app["publisher"].lower(), "version": lambda app: app["version"]}
        shown.sort(key=keys[key], reverse=reverse)
        for column, (column_key, title) in {"#0": ("size", "Размер"), "name": ("name", "Программа"),
                                            "publisher": ("publisher", "Издатель"),
                                            "version": ("version", "Версия")}.items():
            arrow = (" ▼" if reverse else " ▲") if key == column_key else ""
            self.tree.heading(column, text=title + arrow)
        biggest = max((self.effective_size(app) or 0 for app in shown), default=0)

        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        for app in shown:
            size = self.effective_size(app)
            # Полоска показывает размер по сравнению с самой большой программой.
            percent = size / biggest * 100 if size and biggest else 0
            color = T["MUTED"] if app["locked"] else relative_color(percent)
            row = self.tree.insert(
                "", "end", text=f" {format_size(size)}" if size else " —",
                image=self.app.bars.get(percent, color),
                values=(f"📦  {app['name']}" + ("   🔒" if app["locked"] else ""), app["publisher"], app["version"]),
                tags=("protected",) if app["locked"] else (),
            )
            self.rows[row] = app
            if app["id"] == selected_id:
                self.tree.selection_set(row)

        total = sum(self.effective_size(app) or 0 for app in shown)
        text = f"Программ: {len(shown)}" + (f" из {len(self.apps)}" if len(shown) != len(self.apps) else "")
        text += f"  •  вместе занимают примерно {format_size(total)}"
        if self.measure_job:
            text += "  •  считаю размеры…"
        self.status.config(text=text + "  •  🔒 — удалять нельзя (нужна Windows)")

    def uninstall_selected(self):
        """Кнопка "Удалить программу": проверка, вопрос и запуск деинсталлятора."""
        app = self.selected_app()
        if app is None:
            messagebox.showinfo("Ничего не выбрано", "Сначала щёлкни по программе в списке.")
            return
        if app["locked"]:
            messagebox.showwarning("Защита", f"«{app['name']}» удалять нельзя:\n{app['locked']}.")
            return
        agreed = messagebox.askyesno(
            "Удалить программу?",
            f"Удалить программу «{app['name']}»?\n\n"
            "Откроется её собственный деинсталлятор, и он удалит программу.\n"
            "Windows может спросить разрешение администратора.\n\n"
            "Вернуть программу можно только установив её заново.",
            icon="warning", default="no")
        if not agreed:
            return
        if not start_uninstaller(app["command"]):
            messagebox.showerror("Не получилось", "Не удалось запустить удаление: файл деинсталлятора не найден "
                                 "или Windows отказала в запуске.")
            return
        self.status.config(text=f"Запущено удаление «{app['name']}». Список обновится, когда оно закончится.")
        self.app.unlock("uninstall")
        # Следим до 10 минут: когда программа пропадёт из реестра, список обновится сам.
        self.watch = (app["id"], time.time() + 600)
        self.root.after(4000, self.poll_watch)

    def poll_watch(self):
        """Раз в 4 секунды проверяет, исчезла ли удаляемая программа."""
        if not self.watch:
            return
        app_id, deadline = self.watch
        if all(app["id"] != app_id for app in list_apps()):
            self.watch = None
            self.reload_apps()
            self.app.paint_disks()
            self.status.config(text="Программа удалена. Список обновлён.")
        elif time.time() > deadline:
            self.watch = None
        else:
            self.root.after(4000, self.poll_watch)


class FileListTab(Tab):
    """Основа для вкладок "Большие файлы" и "Старые файлы": список файлов с полосками,
    выбор нескольких файлов, удаление в Корзину."""
    empty_text = "Нажми «Проанализировать»."

    def __init__(self, app):
        super().__init__(app)
        self.rows = {}
        self.sort = ("size", True)   # по какому столбцу отсортировано и по убыванию ли

    def get_entries(self):
        """Возвращает список {"path", "size", "stamp"} от большего к меньшему."""
        return []

    def has_data(self):
        """Есть ли что показывать. Обычно нужен готовый анализ."""
        return bool(self.app.analysis)

    def build_top(self, parent):
        """Верхняя панель: по умолчанию "Где искать" с кнопкой анализа."""
        self.app.build_analysis_bar(parent)

    def build_header(self, parent):
        """Дополнительная панель над списком (у вкладок своя)."""

    def build(self, parent):
        app = self.app
        self.build_top(parent)
        self.build_header(parent)
        self.tree = app.make_table(
            parent, [("name", "Файл", 280, "w"), ("folder", "Папка", 380, "w"), ("date", self.date_title, 110, "center")],
            "Размер", multi=True)
        app.attach_menu(self.tree, lambda: [self.rows[row]["path"] for row in self.tree.selection()],
                        self.delete_selected)
        # Клик по заголовку столбца сортирует список (ещё раз — в обратную сторону).
        for column, key in (("#0", "size"), ("name", "name"), ("folder", "folder"), ("date", "date")):
            self.tree.heading(column, command=lambda key=key: self.sort_by(key))
        bar = app.toolbar(parent)
        app.button(bar, "🗑  Удалить выбранные в Корзину", "Danger", self.delete_selected)
        app.button(bar, "📂  В Проводнике", "Tool", self.reveal)
        app.button(bar, "📊  В таблицу (Excel)", "Tool", self.export_csv)
        self.status = app.label(parent, self.empty_text, pady=(0, 12))
        self.tree.bind("<Delete>", lambda event: self.delete_selected())
        self.tree.bind("<Control-a>", self.select_all)

    def restyle(self):
        self.tree.tag_configure("protected", foreground=T["MUTED"])
        self.draw()

    def on_analysis_start(self):
        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        self.status.config(text="Идёт анализ…")

    def on_analysis_done(self):
        self.draw()

    def on_deleted(self, paths):
        self.draw()

    def select_all(self, event=None):
        """Ctrl+A: выбрать все строки."""
        self.tree.selection_set(self.tree.get_children())
        return "break"

    def sort_by(self, key):
        """Сортирует список по столбцу. Повторный клик меняет направление."""
        if self.sort[0] == key:
            self.sort = (key, not self.sort[1])
        else:
            self.sort = (key, key in ("size", "date"))   # размер и дата — сначала большие/свежие
        self.draw()

    def sorted_entries(self, entries):
        key, reverse = self.sort
        keys = {"size": lambda entry: entry["size"], "date": lambda entry: entry["stamp"],
                "name": lambda entry: os.path.basename(entry["path"]).lower(),
                "folder": lambda entry: os.path.dirname(entry["path"]).lower()}
        return sorted(entries, key=keys[key], reverse=reverse)

    def update_headings(self):
        """Рисует стрелку ▼ или ▲ у столбца, по которому идёт сортировка."""
        titles = {"#0": ("size", "Размер"), "name": ("name", "Файл"), "folder": ("folder", "Папка"),
                  "date": ("date", self.date_title)}
        for column, (key, title) in titles.items():
            arrow = (" ▼" if self.sort[1] else " ▲") if self.sort[0] == key else ""
            self.tree.heading(column, text=title + arrow)

    def export_csv(self):
        """Сохраняет список в таблицу, которую открывает Excel."""
        entries = self.sorted_entries(self.get_entries()) if self.has_data() else []
        if not entries:
            messagebox.showinfo("Нечего сохранять", "Список пуст.")
            return
        path = filedialog.asksaveasfilename(
            title="Куда сохранить таблицу?", defaultextension=".csv", filetypes=[("Таблица (Excel)", "*.csv")],
            initialfile="UniTool_spisok.csv", initialdir=os.path.join(os.path.expanduser("~"), "Desktop"))
        if not path:
            return
        try:
            # utf-8-sig и ";" — так русский Excel открывает таблицу без кракозябр.
            with open(path, "w", newline="", encoding="utf-8-sig") as file:
                writer = csv.writer(file, delimiter=";")
                writer.writerow(["Размер (байт)", "Размер", "Имя", "Папка", "Дата"])
                for entry in entries:
                    folder, name = os.path.split(entry["path"])
                    writer.writerow([entry["size"], format_size(entry["size"]), name, folder,
                                     format_date(entry["stamp"])])
            self.app.toast(f"📊 Таблица сохранена: {len(entries)} строк")
        except OSError:
            messagebox.showerror("Не получилось", "Не удалось сохранить таблицу в это место.")

    def draw(self):
        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        self.update_headings()
        if not self.has_data():
            self.status.config(text=self.empty_text)
            return
        entries = self.sorted_entries(self.get_entries())
        biggest = max((entry["size"] for entry in entries), default=0)
        for entry in entries:
            percent = entry["size"] / biggest * 100 if biggest else 0
            locked = protection_reason(entry["path"]) is not None
            color = T["MUTED"] if locked else relative_color(percent)
            folder, name = os.path.split(entry["path"])
            is_folder = entry.get("dir")   # у "Пустых папок" в списке лежат папки, а не файлы
            size_text = " пусто" if is_folder else f" {format_size(entry['size'])}"
            row = self.tree.insert(
                "", "end", text=size_text, image=self.app.bars.get(percent, color),
                values=(f"{'📁' if is_folder else '📄'}  {name}"
                        + ("   🔒" if locked else "   ⚠" if is_risky(entry["path"]) else ""), folder,
                        format_date(entry["stamp"])),
                tags=("protected",) if locked else ())
            self.rows[row] = entry
        total = sum(entry["size"] for entry in entries)
        self.status.config(text=f"Показано: {len(entries)}  •  вместе {format_size(total)}"
                           + "  •  выбирай несколько с Ctrl или Shift  •  🔒 — удалять нельзя" if entries else
                           "Ничего не найдено.")

    def delete_selected(self):
        entries = [(self.rows[row]["path"], self.rows[row]["size"]) for row in self.tree.selection()]
        self.app.delete_to_bin(entries)

    def reveal(self):
        selection = self.tree.selection()
        if selection:
            reveal_in_explorer(self.rows[selection[0]]["path"])


class BigFilesTab(FileListTab):
    """Вкладка "Большие файлы": 300 самых тяжёлых файлов в выбранном месте."""
    title = "🐘 Большие"
    date_title = "Изменён"
    empty_text = "Нажми «Проанализировать», и здесь появятся самые тяжёлые файлы."

    def get_entries(self):
        items = sorted(self.app.analysis.big, reverse=True)
        return [{"path": path, "size": size, "stamp": stamp} for size, path, stamp in items]


class OldFilesTab(FileListTab):
    """Вкладка "Старые файлы": большие файлы, к которым давно не прикасались."""
    title = "🕰 Старые"
    date_title = "Последний раз"
    empty_text = "Нажми «Проанализировать», и здесь появятся большие файлы, которые давно не трогали."
    AGES = {"Больше полугода": 180, "Больше года": 365, "Больше 2 лет": 730, "Больше 3 лет": 1095}

    def build_header(self, parent):
        bar = self.app.toolbar(parent)
        bar.pack_configure(pady=(0, 6))
        ttk.Label(bar, text="Не открывали:", style="Page.TLabel").pack(side="left", padx=(0, 8))
        self.age_var = tk.StringVar(value="Больше года")
        combo = ttk.Combobox(bar, textvariable=self.age_var, values=list(self.AGES), state="readonly", width=18,
                             font=(FONT, 10))
        combo.pack(side="left")
        combo.bind("<<ComboboxSelected>>", lambda event: self.draw())
        ttk.Label(bar, text="  Только файлы от 1 МБ вне папок Windows и Program Files.",
                  style="Page.TLabel").pack(side="left")

    def get_entries(self):
        limit = time.time() - self.AGES[self.age_var.get()] * 86400
        items = sorted((item for item in self.app.analysis.old if item[2] < limit), reverse=True)[:1000]
        return [{"path": path, "size": size, "stamp": stamp} for size, path, stamp in items]


class TypesTab(Tab):
    """Вкладка "По типам": сколько места занимают видео, фото, игры и так далее."""
    title = "📊 Типы"

    def build(self, parent):
        app = self.app
        app.build_analysis_bar(parent)
        self.tree = app.make_table(parent, [("name", "Тип файлов", 340, "w"), ("count", "Файлов", 110, "e"),
                                            ("size", "Размер", 120, "e")], "Доля от всего")
        self.status = app.label(parent, "Нажми «Проанализировать». Двойной клик раскрывает типы внутри группы.",
                                pady=(2, 12))
        self.tree.bind("<Double-1>", self.toggle)

    def toggle(self, event):
        row = self.tree.identify_row(event.y)
        if row:
            self.tree.item(row, open=not self.tree.item(row, "open"))

    def restyle(self):
        self.draw()

    def on_analysis_start(self):
        self.tree.delete(*self.tree.get_children())

    def on_analysis_done(self):
        self.draw()

    def draw(self):
        self.tree.delete(*self.tree.get_children())
        analysis = self.app.analysis
        if not analysis:
            return
        groups = {}   # название группы -> [значок, файлов, байт, {расширение: [файлов, байт]}]
        for extension, (count, size) in analysis.types.items():
            name, icon = EXTENSION_CATEGORY.get(extension, OTHER_CATEGORY)
            group = groups.setdefault(name, [icon, 0, 0, {}])
            group[1] += count
            group[2] += size
            group[3][extension] = [count, size]
        total = analysis.total or 1
        for name, (icon, count, size, extensions) in sorted(groups.items(), key=lambda pair: pair[1][2], reverse=True):
            percent = size / total * 100
            parent = self.tree.insert("", "end", text=f" {percent:.1f}%", open=False,
                                      image=self.app.bars.get(percent, share_color(percent)),
                                      values=(f"{icon}  {name}", f"{count:,}".replace(",", " "), format_size(size)))
            for extension, (ext_count, ext_size) in sorted(extensions.items(), key=lambda pair: pair[1][1],
                                                           reverse=True)[:15]:
                share = ext_size / total * 100
                self.tree.insert(parent, "end", text=f" {share:.1f}%", image=self.app.bars.get(share, T["MUTED"]),
                                 values=(f"      .{extension}" if extension else "      (без расширения)",
                                         f"{ext_count:,}".replace(",", " "), format_size(ext_size)))
        self.status.config(text=f"Всего просмотрено: {analysis.files:,} файлов, {format_size(analysis.total)}"
                           .replace(",", " ") + "  •  двойной клик раскрывает типы внутри группы")


class DuplicatesTab(Tab):
    """Вкладка "Дубликаты": одинаковые файлы, из которых можно оставить одну копию."""
    title = "👯 Дубликаты"

    def __init__(self, app):
        super().__init__(app)
        self.groups = []     # найденные группы одинаковых файлов
        self.rows = {}       # строка -> ("group", группа) или ("file", группа, путь)
        self.job = None

    def build(self, parent):
        app = self.app
        app.build_analysis_bar(parent)
        bar = app.toolbar(parent)
        bar.pack_configure(pady=(0, 6))
        app.button(bar, "👯  Найти дубликаты", "Accent", self.find)
        app.button(bar, "✅  Выбрать лишние", "Tool", self.select_extra)
        app.button(bar, "🗑  Удалить выбранные в Корзину", "Danger", self.delete_selected)
        app.button(bar, "📂  В Проводнике", "Tool", self.reveal)
        self.tree = app.make_table(parent, [("name", "Файл", 300, "w"), ("folder", "Папка", 380, "w"),
                                            ("date", "Изменён", 110, "center")], "Можно освободить", multi=True)
        app.attach_menu(self.tree, lambda: [self.rows[row][2] for row in self.tree.selection()
                                            if self.rows[row][2]], self.delete_selected)
        self.status = app.label(parent, "Сначала нажми «Проанализировать», потом «Найти дубликаты».", pady=(2, 12))
        self.tree.bind("<Delete>", lambda event: self.delete_selected())

    def restyle(self):
        self.tree.tag_configure("protected", foreground=T["MUTED"])
        self.draw()

    def on_analysis_start(self):
        self.stop()
        self.groups = []
        self.draw()
        self.status.config(text="Идёт анализ…")

    def on_analysis_done(self):
        self.status.config(text="Анализ готов. Нажми «Найти дубликаты».")

    def stop(self):
        if self.job:
            self.job.cancel.set()
            self.job = None

    def find(self):
        """Кнопка "Найти дубликаты". (Раньше называлась start и по ошибке вызывалась при запуске программы.)"""
        if not self.app.analysis:
            messagebox.showinfo("Сначала анализ", "Сначала нажми «Проанализировать» (кнопка слева сверху).")
            return
        self.stop()
        job = ScanJob()
        self.job = job
        # Копируем словарь, чтобы он не менялся, пока мы сравниваем файлы.
        groups = {size: list(paths) for size, paths in self.app.analysis.groups.items()}
        threading.Thread(target=find_duplicates, args=(job, groups), daemon=True).start()
        self.check(job)

    def check(self, job):
        if job is not self.job:
            return
        if not job.finished:
            self.status.config(text=f"Сравниваю файлы…  проверено {job.files_seen} из {job.total}")
            self.root.after(300, self.check, job)
            return
        self.job = None
        self.groups = job.items
        self.draw()
        if self.groups:
            self.app.unlock("dups")

    def draw(self):
        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        biggest = max((group["size"] * (len(group["paths"]) - 1) for group in self.groups), default=0)
        for group in self.groups[:500]:
            wasted = group["size"] * (len(group["paths"]) - 1)
            percent = wasted / biggest * 100 if biggest else 0
            parent = self.tree.insert(
                "", "end", text=f" {format_size(wasted)}", open=True,
                image=self.app.bars.get(percent, relative_color(percent)),
                values=(f"👯  {len(group['paths'])} одинаковых по {format_size(group['size'])}", "", ""))
            self.rows[parent] = ("group", group, None)
            for path in group["paths"]:
                folder, name = os.path.split(path)
                try:
                    stamp = format_date(os.stat(path).st_mtime)
                except OSError:
                    stamp = "—"
                locked = protection_reason(path) is not None
                row = self.tree.insert(parent, "end", text="", values=(f"📄  {name}" + ("   🔒" if locked else ""),
                                                                      folder, stamp),
                                       tags=("protected",) if locked else ())
                self.rows[row] = ("file", group, path)
        if self.groups:
            total = sum(group["size"] * (len(group["paths"]) - 1) for group in self.groups)
            self.status.config(text=f"Групп: {len(self.groups)}  •  лишние копии занимают {format_size(total)}"
                               "  •  «Выбрать лишние» оставляет самый старый файл в каждой группе")
        elif self.app.analysis and not self.job:
            self.status.config(text="Дубликатов не найдено (или ещё не искали).")

    def select_extra(self):
        """Выбирает в каждой группе все файлы, кроме самого старого (оригинала)."""
        chosen = []
        for group_row in self.tree.get_children():
            _kind, group, _path = self.rows[group_row]
            stamps = {}
            for path in group["paths"]:
                try:
                    stamps[path] = os.stat(path).st_mtime
                except OSError:
                    stamps[path] = float("inf")
            keep = min(group["paths"], key=lambda path: stamps[path])
            for row in self.tree.get_children(group_row):
                if self.rows[row][2] != keep and protection_reason(self.rows[row][2]) is None:
                    chosen.append(row)
        self.tree.selection_set(chosen)
        self.status.config(text=f"Выбрано лишних файлов: {len(chosen)}. Проверь список и нажми «Удалить».")

    def delete_selected(self):
        picked = [self.rows[row] for row in self.tree.selection() if self.rows[row][0] == "file"]
        if not picked:
            messagebox.showinfo("Ничего не выбрано", "Выбери файлы-копии (не строки с «одинаковых»).")
            return
        # Защита от ошибки: в каждой группе должна остаться хотя бы одна копия.
        count = {}
        for _kind, group, _path in picked:
            count[id(group)] = count.get(id(group), 0) + 1
        for _kind, group, _path in picked:
            if count[id(group)] >= len(group["paths"]):
                messagebox.showwarning("Оставь одну копию",
                                       "Ты выбрал ВСЕ одинаковые файлы в одной из групп. Оставь хотя бы одну копию.")
                return
        entries = [(path, group["size"]) for _kind, group, path in picked]
        self.app.delete_to_bin(entries)

    def reveal(self):
        for row in self.tree.selection():
            if self.rows[row][2]:
                reveal_in_explorer(self.rows[row][2])
                return

    def on_deleted(self, paths):
        gone = [normalize(path) for path in paths]
        for group in self.groups:
            group["paths"] = [path for path in group["paths"]
                              if not any(is_inside(normalize(path), folder) for folder in gone)]
        self.groups = [group for group in self.groups if len(group["paths"]) > 1]
        self.draw()


class CleanTab(Tab):
    """Вкладка "Очистка": временные файлы, кэши и Корзина — с галочками."""
    title = "🧹 Очистка"

    def __init__(self, app):
        super().__init__(app)
        self.places = junk_places()
        self.sizes = {}          # ключ -> байты
        self.vars = {}           # ключ -> галочка
        self.size_labels = {}
        self.canvases = {}
        self.job = None
        self.busy = False

    def build(self, parent):
        app = self.app
        bar = app.toolbar(parent)
        app.button(bar, "🧹  Очистить выбранное", "Danger", self.clean)
        app.button(bar, "🔄  Посчитать заново", "Tool", self.scan)
        self.total_label = ttk.Label(bar, style="PagePath.TLabel")
        self.total_label.pack(side="left", padx=12)

        app.label(parent, "Это мусор: он стирается НАСОВСЕМ (как в «Очистке диска» Windows), в Корзину не попадает.",
                  bold=True)
        self.list_frame = ttk.Frame(parent, style="Page.TFrame")
        self.list_frame.pack(fill="both", expand=True, padx=16)
        self.list_frame.columnconfigure(1, weight=1)
        for index, place in enumerate(self.places):
            var = tk.BooleanVar(value=place["default"])
            var.trace_add("write", lambda *args: self.update_total())
            self.vars[place["key"]] = var
            ttk.Checkbutton(self.list_frame, text=place["name"], variable=var, style="Page.TCheckbutton"
                            ).grid(row=index * 2, column=0, sticky="w", pady=(10, 0))
            canvas = self.app.themed(tk.Canvas(self.list_frame, height=int(12 * app.scale), width=int(170 * app.scale),
                                               highlightthickness=0), bg="CARD")
            canvas.grid(row=index * 2, column=1, sticky="e", padx=10, pady=(10, 0))
            self.canvases[place["key"]] = canvas
            # Полоску надо нарисовать заново, когда у холста появился размер.
            canvas.bind("<Configure>", lambda event, key=place["key"]: self.paint_bar(key))
            size_label = ttk.Label(self.list_frame, style="PagePath.TLabel", width=11, anchor="e")
            size_label.grid(row=index * 2, column=2, sticky="e", pady=(10, 0))
            self.size_labels[place["key"]] = size_label
            ttk.Label(self.list_frame, text=place["note"], style="Page.TLabel").grid(
                row=index * 2 + 1, column=0, columnspan=3, sticky="w", padx=(26, 0))
        self.status = app.label(parent, "", pady=(8, 12))
        self.status.pack_configure(side="bottom")

    def start(self):
        self.scan()

    def restyle(self):
        self.draw()

    def scan(self):
        """Считает, сколько места занимает мусор в каждом месте."""
        if self.busy:
            return
        if self.job:
            self.job.cancel.set()
        self.sizes = {}
        job = ScanJob()
        self.job = job
        self.status.config(text="Считаю мусор…")
        self.draw()

        def work():
            self.sizes = junk_sizes(self.places, job)
            job.finished = True

        threading.Thread(target=work, daemon=True).start()
        self.check_scan(job)

    def check_scan(self, job):
        if job is not self.job:
            return
        self.draw()
        if not job.finished:
            self.root.after(400, self.check_scan, job)
            return
        self.job = None
        self.status.config(text="Готово. Поставь галочки и нажми «Очистить выбранное».")

    def paint_bar(self, key):
        """Рисует полоску одной строки: размер по сравнению с самым большим мусором."""
        biggest = max(self.sizes.values(), default=0)
        size = self.sizes.get(key)
        fraction = size / biggest if size and biggest else 0
        draw_pill(self.canvases[key], fraction, relative_color(fraction * 100))

    def draw(self):
        for place in self.places:
            key = place["key"]
            size = self.sizes.get(key)
            self.size_labels[key].config(text=format_size(size) if size is not None else "считаю…")
            self.paint_bar(key)
        self.update_total()

    def update_total(self):
        chosen = sum(self.sizes.get(place["key"], 0) for place in self.places if self.vars[place["key"]].get())
        self.total_label.config(text=f"Можно освободить: {format_size(chosen)}")

    def clean(self):
        if self.busy or self.job:
            messagebox.showinfo("Подожди", "Сначала дождись конца подсчёта.")
            return
        chosen = [place for place in self.places if self.vars[place["key"]].get()]
        if not chosen:
            messagebox.showinfo("Ничего не выбрано", "Поставь хотя бы одну галочку.")
            return
        names = "\n".join("• " + place["name"] for place in chosen)
        total = sum(self.sizes.get(place["key"], 0) for place in chosen)
        warning = ("\n\nКорзина будет очищена — файлы из неё вернуть не получится!"
                   if any(place["key"] == "bin" for place in chosen) else "")
        if not messagebox.askyesno(
                "Стереть мусор насовсем?",
                f"Будет удалено НАСОВСЕМ (не в Корзину):\n\n{names}\n\nПримерно {format_size(total)}.{warning}\n\n"
                "Занятые файлы останутся на месте. Продолжить?", icon="warning", default="no"):
            return

        self.busy = True
        before = dict(self.sizes)
        job = ScanJob()
        self.job = job
        self.status.config(text="Очищаю…")

        def work():
            for place in chosen:
                if place["key"] == "bin":
                    empty_recycle_bin()
                else:
                    for path in place["paths"]:
                        clean_folder(path, place["recent"], job)
            self.sizes = junk_sizes(self.places, job)   # считаем заново, чтобы узнать, сколько освободили
            freed = sum(max(0, before.get(place["key"], 0) - self.sizes.get(place["key"], 0)) for place in chosen)
            job.items = freed
            job.finished = True

        threading.Thread(target=work, daemon=True).start()
        self.check_clean(job)

    def check_clean(self, job):
        if not job.finished:
            self.root.after(400, self.check_clean, job)
            return
        self.busy = False
        self.job = None
        self.draw()
        self.app.paint_disks()
        self.status.config(text=f"Готово! Освобождено: {format_size(job.items)}. "
                           "Если что-то осталось, эти файлы сейчас заняты программами.")
        self.app.snapshot_history(force=True)
        self.app.toast(f"🧹 Освобождено: {format_size(job.items)}", COLOR_GREEN)
        self.app.add_freed(job.items)
        self.app.unlock("first_clean")


class StartupTab(Tab):
    """Вкладка "Автозагрузка": что запускается вместе с Windows. Можно отключать и включать."""
    title = "🚀 Автозагрузка"

    def __init__(self, app):
        super().__init__(app)
        self.entries = []
        self.rows = {}

    def build(self, parent):
        app = self.app
        bar = app.toolbar(parent)
        app.button(bar, "⏯  Включить / отключить", "Accent", self.toggle_selected)
        app.button(bar, "🔄  Обновить", "Tool", self.reload)
        app.label(parent, "Программы, которые запускаются вместе с Windows (чем меньше включено, тем быстрее старт)",
                  bold=True)
        self.tree = app.make_table(parent, [("name", "Программа", 260, "w"), ("command", "Что запускается", 420, "w"),
                                            ("where", "Откуда", 200, "w")], "Состояние", first_width=150)
        self.status = app.label(parent, "", pady=(2, 12))
        self.tree.tag_configure("off", foreground=T["MUTED"])
        self.tree.bind("<Double-1>", lambda event: self.toggle_selected() if self.tree.identify_row(event.y) else None)

    def start(self):
        self.reload()

    def on_show(self):
        self.reload()

    def restyle(self):
        self.tree.tag_configure("off", foreground=T["MUTED"])
        self.tree.tag_configure("protected", foreground=T["MUTED"])
        self.draw()

    def reload(self):
        self.entries = list_startup()
        self.draw()

    def draw(self):
        selected = self.tree.selection()
        selected_id = self.rows[selected[0]]["id"] if selected else None
        self.tree.delete(*self.tree.get_children())
        self.rows = {}
        for entry in self.entries:
            row = self.tree.insert("", "end", text="  ✅ Включено" if entry["enabled"] else "  ⛔ Отключено",
                                   values=(entry["name"] + ("   🔒" if entry["locked"] else ""), entry["command"],
                                           entry["where"]),
                                   tags=() if entry["enabled"] else ("off",))
            self.rows[row] = entry
            if entry["id"] == selected_id:
                self.tree.selection_set(row)
        enabled = sum(1 for entry in self.entries if entry["enabled"])
        self.status.config(text=f"Включено: {enabled} из {len(self.entries)}  •  Ничего не удаляется: "
                           "отключённое можно включить обратно  •  изменения заработают при следующем запуске Windows")

    def toggle_selected(self):
        selection = self.tree.selection()
        if not selection:
            messagebox.showinfo("Ничего не выбрано", "Сначала щёлкни по строке в списке.")
            return
        entry = self.rows[selection[0]]
        if entry["locked"]:
            messagebox.showwarning("Защита", "Это защита Windows. Её отключать нельзя.")
            return
        try:
            set_startup_enabled(entry["approved"], entry["approved_name"], not entry["enabled"])
        except OSError:
            messagebox.showerror("Не получилось", "Windows не разрешила изменить эту запись.")
            return
        self.reload()
        if entry["enabled"]:   # раньше было включено, теперь отключили
            self.app.unlock("startup")


class DashboardTab(Tab):
    """Главная: кольцо диска, сколько можно освободить, график и здоровье диска."""
    title = "🏠 Главная"

    def __init__(self, app):
        super().__init__(app)
        self.donut_progress = 1.0   # от 0 до 1: насколько кольцо уже "заполнилось" (для анимации)
        self.numbers = {}           # что сейчас написано на экране: ключ -> число

    def build(self, parent):
        app = self.app
        body = ttk.Frame(parent, style="Page.TFrame")
        body.pack(fill="both", expand=True, padx=18, pady=16)
        body.columnconfigure(0, weight=1, uniform="half")
        body.columnconfigure(1, weight=1, uniform="half")
        body.rowconfigure(0, weight=1)
        left = ttk.Frame(body, style="Page.TFrame")
        left.grid(row=0, column=0, sticky="nsew", padx=(0, 14))
        right = ttk.Frame(body, style="Page.TFrame")
        right.grid(row=0, column=1, sticky="nsew", padx=(14, 0))

        # Левая половина: выбор диска, кольцо и график свободного места.
        pick = ttk.Frame(left, style="Page.TFrame")
        pick.pack(fill="x")
        ttk.Label(pick, text="Диск:", style="PagePath.TLabel").pack(side="left", padx=(0, 8))
        self.drive_var = tk.StringVar(value=os.environ.get("SystemDrive", "C:"))
        self.drive_combo = ttk.Combobox(pick, textvariable=self.drive_var, state="readonly", width=6,
                                        font=(FONT, 11))
        self.drive_combo.pack(side="left")
        self.drive_combo.bind("<<ComboboxSelected>>", lambda event: self.change_drive())
        self.canvas = app.themed(tk.Canvas(left, highlightthickness=0), bg="CARD")
        self.canvas.pack(fill="both", expand=True, pady=6)
        self.canvas.bind("<Configure>", lambda event: self.draw_donut())
        self.history_canvas = app.themed(tk.Canvas(left, height=int(96 * app.scale), highlightthickness=0), bg="CARD")
        self.history_canvas.pack(fill="x", pady=(2, 4))
        self.history_canvas.bind("<Configure>", lambda event: self.draw_history())
        self.tip = ttk.Label(left, style="Page.TLabel", wraplength=int(430 * app.scale), justify="left")
        self.tip.pack(fill="x")

        # Правая половина: сколько можно освободить.
        ttk.Label(right, text="Что можно освободить", style="PagePath.TLabel").pack(anchor="w")
        self.total_label = ttk.Label(right, text="…", style="Page.TLabel")
        self.total_label.configure(font=(FONT, 30, "bold"), foreground=COLOR_GREEN)
        self.total_label.pack(anchor="w", pady=(0, 10))
        table = ttk.Frame(right, style="Page.TFrame")
        table.pack(fill="x")
        table.columnconfigure(0, weight=1)
        rows = [("junk", "🧹  Мусор и кэши", CleanTab), ("bin", "♻  Корзина", CleanTab),
                ("dups", "👯  Дубликаты", DuplicatesTab), ("old", "🕰  Старые файлы", OldFilesTab),
                ("big", "🐘  Самый большой", BigFilesTab)]
        self.value_labels = {}
        for index, (key, title, cls) in enumerate(rows):
            ttk.Label(table, text=title, style="PagePath.TLabel").grid(row=index, column=0, sticky="w", pady=6)
            value = ttk.Label(table, text="…", style="Page.TLabel", width=13, anchor="e")
            value.configure(font=(FONT, 11, "bold"))
            value.grid(row=index, column=1, padx=10)
            ttk.Button(table, text="Открыть ›", style="Tool.TButton",
                       command=lambda cls=cls: app.show_tab(cls)).grid(row=index, column=2)
            self.value_labels[key] = value
        actions = ttk.Frame(right, style="Page.TFrame")
        actions.pack(fill="x", pady=(16, 0))
        app.button(actions, "🧹  Быстрая очистка", "Accent", lambda: app.show_tab(CleanTab))
        app.button(actions, "🔍  Проанализировать мою папку", "Tool", self.analyze_home)

        # Карточка "Здоровье диска": настоящее состояние диска по данным Windows.
        self.health_canvas = app.themed(tk.Canvas(right, height=int(150 * app.scale), highlightthickness=0), bg="CARD")
        self.health_canvas.pack(fill="x", pady=(18, 0))
        self.health_canvas.bind("<Configure>", lambda event: self.draw_health())

    def start(self):
        self.refresh()

    def on_show(self):
        self.update_values()
        self.play_donut()

    def restyle(self):
        self.draw_donut()
        self.draw_history()
        self.draw_health()

    def on_analysis_done(self):
        self.update_values()

    def analyze_home(self):
        self.app.target_var.set("Моя папка пользователя")
        self.app.start_analysis()
        self.app.show_tab(BigFilesTab)

    def refresh(self):
        """Обновляет данные и ставит таймер на следующий раз."""
        self.update_values()
        self.root.after(2500, self.refresh)

    def change_drive(self):
        self.draw_history()
        self.draw_health()
        self.play_donut()

    def play_donut(self):
        """Анимация: кольцо плавно заполняется от нуля до нужного значения."""
        def step(progress):
            self.donut_progress = progress
            self.draw_donut()
        self.app.animate("donut", 750, step)

    def draw_donut(self):
        """Рисует кольцо: сколько на диске занято и сколько свободно."""
        canvas = self.canvas
        canvas.delete("all")
        width, height = canvas.winfo_width(), canvas.winfo_height()
        if width < 120 or height < 120:
            return
        try:
            usage = shutil.disk_usage(self.drive_var.get() + "\\")
        except OSError:
            return
        percent = usage.used / usage.total * 100 if usage.total else 0
        size = min(width, height) - 24
        thickness = max(12, int(size * 0.095))
        cx, cy = width / 2, height / 2
        box = (cx - size / 2 + thickness / 2, cy - size / 2 + thickness / 2,
               cx + size / 2 - thickness / 2, cy + size / 2 - thickness / 2)
        canvas.create_oval(*box, outline=T["TRACK"], width=thickness)
        shown = percent * self.donut_progress
        if shown > 0.3:
            canvas.create_arc(*box, start=90, extent=-min(359.9, shown * 3.6), style="arc",
                              outline=disk_color(percent), width=thickness)
        canvas.create_text(cx, cy - size * 0.08, text=format_size(usage.free * self.donut_progress
                                                                  + usage.total * (1 - self.donut_progress)),
                           fill=T["TEXT"], font=(FONT, max(16, int(size * 0.1)), "bold"))
        canvas.create_text(cx, cy + size * 0.04, text="свободно", fill=COLOR_GREEN, font=(FONT, 13, "bold"))
        canvas.create_text(cx, cy + size * 0.13, fill=T["MUTED"], font=(FONT, 10),
                           text=f"занято {format_size(usage.used)} из {format_size(usage.total)}  ·  {percent:.0f}%")

    def draw_history(self):
        """Рисует график: как менялось свободное место на выбранном диске."""
        canvas = self.history_canvas
        canvas.delete("all")
        width, height = canvas.winfo_width(), canvas.winfo_height()
        if width < 60:
            return
        points = self.app.settings.get("history", {}).get(self.drive_var.get(), [])
        if len(points) < 2:
            canvas.create_text(width / 2, height / 2, width=width - 24, justify="center", fill=T["MUTED"],
                               font=(FONT, 9), text="📈 График свободного места появится, когда программа "
                                                    "поработает несколько раз: она запоминает его сама.")
            return
        times = [point[0] for point in points]
        values = [point[1] for point in points]
        low, high = min(values), max(values)
        pad, top, bottom = 8, 24, height - 8
        xs = [pad + (t - times[0]) / ((times[-1] - times[0]) or 1) * (width - 2 * pad) for t in times]
        ys = [bottom - (v - low) / ((high - low) or 1) * (bottom - top) for v in values]
        line = [coord for pair in zip(xs, ys) for coord in pair]
        canvas.create_polygon([xs[0], bottom] + line + [xs[-1], bottom], fill=blend(T["CARD"], T["ACCENT"], 0.78),
                              outline="")
        canvas.create_line(line, fill=T["ACCENT"], width=2)
        canvas.create_oval(xs[-1] - 4, ys[-1] - 4, xs[-1] + 4, ys[-1] + 4, fill=T["ACCENT"], outline=T["CARD"], width=2)
        delta = values[-1] - values[0]
        span = times[-1] - times[0]
        span_text = f"{span / 60:.0f} мин" if span < 3600 else f"{span / 3600:.0f} ч" if span < 86400 else f"{span / 86400:.0f} дн"
        canvas.create_text(pad, 2, anchor="nw", fill=T["MUTED"], font=(FONT, 9, "bold"),
                           text=f"Свободное место {self.drive_var.get()}: {'+' if delta >= 0 else '−'}{format_size(abs(delta))} за {span_text}")

    def draw_health(self):
        """Карточка "Здоровье диска": настоящее состояние выбранного диска по данным Windows."""
        canvas = self.health_canvas
        canvas.delete("all")
        width, height = canvas.winfo_width(), canvas.winfo_height()
        if width < 120:
            return
        s = self.app.scale
        canvas.create_rectangle(1, 1, width - 2, height - 2, fill=blend(T["CARD"], T["ACCENT"], 0.9),
                                outline=T["BORDER"])
        letter = self.drive_var.get()[:1].upper()
        health = self.app.health
        if health is None:
            canvas.create_text(16, 10 * s, anchor="nw", text="❤  Здоровье диска", fill=T["TEXT"], font=(FONT, 12, "bold"))
            canvas.create_text(16, 40 * s, anchor="nw", text="Проверяю состояние диска…", fill=T["MUTED"], font=(FONT, 10))
            return
        disk = next((item for item in (health or []) if letter in disk_letters(item)), None)
        score = disk_health_score(disk) if disk else None
        if score is None:
            canvas.create_text(16, 10 * s, anchor="nw", text=f"❤  Здоровье диска {letter}:", fill=T["TEXT"],
                               font=(FONT, 12, "bold"))
            canvas.create_text(16, 40 * s, anchor="nw", width=width - 32, fill=T["MUTED"], font=(FONT, 10),
                               text="Нет данных: Windows не сообщила состояние этого диска "
                                    "(так бывает с флешками и виртуальными дисками).")
            return

        color = COLOR_GREEN if score >= 70 else COLOR_ORANGE if score >= 40 else COLOR_DANGER
        word = "отлично" if score >= 90 else "хорошо" if score >= 70 else "есть проблемы" if score >= 40 else "плохо"
        canvas.create_text(16, 10 * s, anchor="nw", text=f"❤  Здоровье диска {letter}: {score} из 100 — {word}",
                           fill=color, font=(FONT, 12, "bold"))
        bar_y = 44 * s
        canvas.create_line(16, bar_y, width - 16, bar_y, width=10, capstyle="round", fill=T["TRACK"])
        canvas.create_line(16, bar_y, 16 + (width - 32) * max(0.02, score / 100), bar_y, width=10,
                           capstyle="round", fill=color)
        kind = " · ".join(part for part in (disk.get("Name"), disk.get("Media"), disk.get("Bus")) if part)
        canvas.create_text(16, 58 * s, anchor="nw", text=kind, fill=T["TEXT"], font=(FONT, 10, "bold"))

        details = [f"Состояние: {HEALTH_WORDS.get(str(disk.get('Health')).lower(), disk.get('Health'))}"]
        temp, wear, hours = disk.get("Temp"), disk.get("Wear"), disk.get("Hours")
        if isinstance(temp, (int, float)) and temp > 0:
            details.append(f"температура {temp:.0f} °C")
        if isinstance(wear, (int, float)):
            details.append(f"износ {wear:.0f}%")
        if isinstance(hours, (int, float)):
            details.append(f"работает {hours / 24:.0f} дн.")
        errors = (disk.get("ReadErr") or 0) + (disk.get("WriteErr") or 0)
        if errors:
            details.append(f"ошибок чтения и записи: {errors}")
        canvas.create_text(16, 80 * s, anchor="nw", width=width - 32, text=" · ".join(details),
                           fill=T["MUTED"], font=(FONT, 9))
        if not isinstance(temp, (int, float)) and not isinstance(wear, (int, float)):
            canvas.create_text(16, 100 * s, anchor="nw", width=width - 32, fill=T["MUTED"], font=(FONT, 9),
                               text="Температуру и износ Windows для этого диска не сообщает.")
        canvas.create_text(16, height - 8, anchor="sw", fill=T["MUTED"], font=(FONT, 8),
                           text="Оценка по данным самого диска, а не по свободному месту.")

    def set_number(self, key, label, value, fallback):
        """Пишет размер в надпись. Если число изменилось, оно плавно "набегает"."""
        if value is None:
            label.config(text=fallback)
            self.numbers.pop(key, None)
            return
        old = self.numbers.get(key)
        self.numbers[key] = value
        if old is None or old == value:
            label.config(text=format_size(value))
            return
        self.app.animate(("number", key), 600, lambda p: label.config(text=format_size(old + (value - old) * p)))

    def update_values(self):
        app = self.app
        letters = [drive["letter"] + ":" for drive in list_drives()]
        if list(self.drive_combo["values"]) != letters:
            self.drive_combo["values"] = letters
            if self.drive_var.get() not in letters and letters:
                self.drive_var.set(letters[0])
        self.draw_donut()
        self.draw_history()
        self.draw_health()

        clean = app.tab_of(CleanTab)
        junk = sum(clean.sizes.get(place["key"], 0) for place in clean.places
                   if place["default"] and place["key"] != "bin") if clean.sizes else None
        recycle = clean.sizes.get("bin") if clean.sizes else None
        groups = app.tab_of(DuplicatesTab).groups
        duplicates = sum(group["size"] * (len(group["paths"]) - 1) for group in groups) if groups else None
        analysis = app.analysis
        old = (sum(size for size, _path, stamp in analysis.old if stamp < time.time() - 365 * 86400)
               if analysis else None)
        big = max(analysis.big)[0] if analysis and analysis.big else None

        shown = {"junk": junk, "bin": recycle, "dups": duplicates, "old": old, "big": big}
        for key, label in self.value_labels.items():
            self.set_number(key, label, shown[key], "нужен анализ" if key in ("dups", "old", "big") else "считаю…")
        self.set_number("total", self.total_label, (junk or 0) + (recycle or 0) + (duplicates or 0), "…")

        try:
            usage = shutil.disk_usage(self.drive_var.get() + "\\")
            free_percent = usage.free / usage.total * 100
        except OSError:
            free_percent = 100
        if free_percent < 10:
            tip = "⚠ Диск почти заполнен: свободно меньше 10%. Начни с «Быстрой очистки» и раздела «Большие»."
        elif junk and junk > 1024 ** 3:
            tip = f"💡 Быстрая очистка освободит около {format_size(junk)} безопасного мусора."
        else:
            tip = "👍 Места достаточно. Нажми «Проанализировать мою папку», чтобы найти, что занимает больше всего."
        self.tip.config(text=tip)


# Цвета блоков на карте диска.
MAP_COLORS = ["#4f8ef7", "#e0707f", "#5bb98c", "#e8a33d", "#9b7fe0", "#3fb5c9",
              "#d9779e", "#7aa650", "#d98a4a", "#6b86c9", "#c4b13f", "#8c7b6b"]


def blend(color, other, amount):
    """Смешивает два цвета вида #RRGGBB. amount от 0 (первый цвет) до 1 (второй)."""
    first = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    second = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(a + (b - a) * amount):02x}" for a, b in zip(first, second))


def squarify(sizes, x, y, width, height):
    """Раскладывает блоки по прямоугольнику так, чтобы они были почти квадратными.
    sizes — размеры по убыванию (больше нуля). Возвращает (x, y, ширина, высота) для каждого."""
    total = sum(sizes)
    if total <= 0 or width <= 0 or height <= 0:
        return [(x, y, 0, 0)] * len(sizes)
    areas = [size / total * width * height for size in sizes]

    def worst(row, side):
        # Насколько самый "кривой" блок ряда далёк от квадрата (1 — идеальный квадрат).
        row_sum = sum(row)
        return max(max(side * side * area / (row_sum * row_sum), row_sum * row_sum / (side * side * area))
                   for area in row)

    rects = []
    index = 0
    while index < len(areas):
        side = min(width, height)
        row = [areas[index]]
        next_index = index + 1
        while next_index < len(areas) and worst(row + [areas[next_index]], side) <= worst(row, side):
            row.append(areas[next_index])
            next_index += 1
        row_area = sum(row)
        if width >= height:      # ряд становится столбцом слева
            column = row_area / height
            offset = y
            for area in row:
                block = area / column if column else 0
                rects.append((x, offset, column, block))
                offset += block
            x += column
            width -= column
        else:                    # ряд становится полосой сверху
            strip = row_area / width
            offset = x
            for area in row:
                block = area / strip if strip else 0
                rects.append((offset, y, block, strip))
                offset += block
            y += strip
            height -= strip
        index = next_index
    return rects


class MapTab(Tab):
    """Карта диска: большие блоки — большие папки. Клик по папке открывает её."""
    title = "🗺 Карта"

    def __init__(self, app):
        super().__init__(app)
        self.path = None
        self.items = []
        self.job = None
        self.rects = []       # (x1, y1, x2, y2, данные) для каждого нарисованного блока
        self.redraw_id = None

    def build(self, parent):
        app = self.app
        if not app.targets:
            app.make_targets()
        toolbar = app.toolbar(parent)
        ttk.Label(toolbar, text="Что показать:", style="Page.TLabel").pack(side="left", padx=(0, 8))
        self.target_var = tk.StringVar(value="Моя папка пользователя")
        self.combo = ttk.Combobox(toolbar, textvariable=self.target_var, values=list(app.targets),
                                  state="readonly", width=24, font=(FONT, 10))
        self.combo.pack(side="left", padx=(0, 8))
        app.button(toolbar, "🗺  Показать", "Accent", self.show_target)
        app.button(toolbar, "⬆  Наверх", "Tool", self.go_up)
        self.path_label = app.label(parent, "Выбери место и нажми «Показать».", bold=True, pady=(0, 4))
        self.canvas = app.themed(tk.Canvas(parent, highlightthickness=0), bg="CARD")
        self.canvas.pack(fill="both", expand=True, padx=14, pady=(0, 6))
        self.status = app.label(parent, "Чем больше блок, тем больше места занимает папка или файл.", pady=(2, 12))
        self.canvas.bind("<Configure>", lambda event: self.schedule_draw())
        self.canvas.bind("<Motion>", self.on_motion)
        self.canvas.bind("<Button-1>", self.on_click)

    def restyle(self):
        self.draw()

    def on_show(self):
        self.combo["values"] = list(self.app.targets)
        if self.path is None and not self.job:
            self.show_target()

    def show_target(self):
        path = self.app.targets.get(self.target_var.get())
        if path:
            self.show(path)

    def show(self, path):
        """Считает размеры внутри папки (уже посчитанное берётся из памяти) и рисует карту."""
        if self.job:
            self.job.cancel.set()
        self.path = path
        self.items = []
        self.path_label.config(text=path)
        self.draw()
        job = ScanJob(path)
        self.job = job
        threading.Thread(target=scan_worker, args=(job, self.app.files_tab.sizes), daemon=True).start()
        self.check(job)

    def check(self, job):
        if job is not self.job:
            return
        if not job.finished:
            self.status.config(text=f"Считаю…  просмотрено файлов: {job.files_seen:,}".replace(",", " "))
            self.root.after(150, self.check, job)
            return
        self.job = None
        self.items = job.items
        self.status.config(text=job.failure or "Наведи на блок, чтобы узнать подробности. Клик по папке открывает её.")
        self.draw()
        if self.items:
            self.app.unlock("map")

    def go_up(self):
        if self.path:
            parent = os.path.dirname(self.path)
            if parent and parent != self.path:
                self.show(parent)

    def schedule_draw(self):
        """При изменении размера окна рисуем заново, но не на каждый пиксель."""
        if self.redraw_id:
            self.root.after_cancel(self.redraw_id)
        self.redraw_id = self.root.after(80, self.draw)

    def draw(self):
        canvas = self.canvas
        canvas.delete("all")
        self.rects = []
        width, height = canvas.winfo_width(), canvas.winfo_height()
        if width < 40 or height < 40:
            return
        scale = self.app.scale
        entries = [item for item in self.items if item["size"] > 0]
        if not entries:
            canvas.create_text(width / 2, height / 2, fill=T["MUTED"], font=(FONT, 12),
                               text="Здесь пока пусто" if self.items or not self.job else "Считаю…")
            return
        shown = entries[:60]
        rest = sum(item["size"] for item in entries[60:])
        if rest:
            shown = shown + [{"name": "Остальное", "size": rest, "kind": "rest", "path": None}]
        total = sum(item["size"] for item in shown)

        for index, (entry, (x, y, w, h)) in enumerate(zip(shown, squarify([e["size"] for e in shown], 0, 0, width, height))):
            base = MAP_COLORS[index % len(MAP_COLORS)]
            if entry["kind"] == "rest":
                color = T["TRACK"]
            elif entry["kind"] == "folder":
                color = base
            else:
                color = blend(base, "#000000", 0.28)   # файлы темнее папок
            canvas.create_rectangle(x, y, x + w, y + h, fill=color, outline=T["CARD"], width=2)
            if w > 70 * scale and h > 36 * scale:
                chars = max(3, int((w - 14) / (7.5 * scale)))
                name = entry["name"] if len(entry["name"]) <= chars else entry["name"][:chars - 1] + "…"
                text = name + (f"\n{format_size(entry['size'])}" if h > 58 * scale else "")
                canvas.create_text(x + 8, y + 6, anchor="nw", text=text, width=max(10, w - 12),
                                   fill=T["TEXT"] if entry["kind"] == "rest" else "white",
                                   font=(FONT, 10, "bold"))
            self.rects.append((x, y, x + w, y + h, entry, entry["size"] / total * 100))

    def block_at(self, x, y):
        """Какой блок под мышью: (данные, процент, рамка) или (None, 0, None)."""
        for x1, y1, x2, y2, entry, percent in self.rects:
            if x1 <= x <= x2 and y1 <= y <= y2:
                return entry, percent, (x1, y1, x2, y2)
        return None, 0, None

    def on_motion(self, event):
        entry, percent, box = self.block_at(event.x, event.y)
        self.canvas.delete("hover")
        if entry:
            kind = {"folder": "папка", "file": "файл", "link": "ссылка", "rest": "мелкие элементы"}[entry["kind"]]
            self.status.config(text=f"{entry['name']}  —  {format_size(entry['size'])}  ({percent:.1f}%)  ·  {kind}")
            self.canvas.config(cursor="hand2" if entry["kind"] == "folder" else "")
            # Белая рамка вокруг блока под мышью.
            self.canvas.create_rectangle(box[0] + 2, box[1] + 2, box[2] - 2, box[3] - 2, outline="white",
                                         width=3, tags="hover")

    def on_click(self, event):
        entry, _percent, _box = self.block_at(event.x, event.y)
        if entry and entry["kind"] == "folder":
            self.show(entry["path"])


def search_worker(job, root, query, mode, min_size=0, limit=1000):
    """Второй работник: ищет файлы по части имени или пустые папки."""
    lock = threading.Lock()
    found = []

    def read_folder(path):
        subfolders = []
        entries_count = 0
        try:
            with os.scandir(path) as entries:
                for entry in entries:
                    entries_count += 1
                    kind, size, _ok = describe_entry(entry)
                    if kind == "folder":
                        subfolders.append(entry.path)
                    elif mode == "files" and kind == "file" and size >= min_size and query in entry.name.lower():
                        with lock:
                            if len(found) < limit:
                                found.append({"path": entry.path, "size": size, "dir": False,
                                              "stamp": entry.stat(follow_symlinks=False).st_mtime})
                            else:
                                job.failure = f"Показаны первые {limit} результатов. Уточни запрос."
        except OSError:
            return subfolders
        job.files_seen += 1
        if mode == "empty" and entries_count == 0 and path != root and not in_system_area(path):
            try:
                stamp = os.stat(path).st_mtime
            except OSError:
                stamp = 0
            with lock:
                if len(found) < limit:
                    found.append({"path": path, "size": 0, "dir": True, "stamp": stamp})
        return subfolders

    try:
        run_parallel([root], job, read_folder)
        if mode == "files":
            found.sort(key=lambda item: item["size"], reverse=True)
        else:
            found.sort(key=lambda item: item["path"].lower())
        job.items = found
    except ScanCancelled:
        pass
    finally:
        job.finished = True


class SearchTab(FileListTab):
    """Поиск файлов по имени и поиск пустых папок."""
    title = "🔎 Поиск"
    date_title = "Изменён"
    empty_text = "Введи часть имени файла и нажми «Найти». Или выбери «Пустые папки»."
    MODES = ("Файлы по имени", "Пустые папки")
    SIZES = {"любой размер": 0, "от 10 МБ": 10 << 20, "от 100 МБ": 100 << 20, "от 1 ГБ": 1 << 30}

    def __init__(self, app):
        super().__init__(app)
        self.results = []
        self.searched = False
        self.job = None

    def build_top(self, parent):
        app = self.app
        if not app.targets:
            app.make_targets()
        bar = app.toolbar(parent)
        ttk.Label(bar, text="Где:", style="Page.TLabel").pack(side="left", padx=(0, 6))
        combo = ttk.Combobox(bar, textvariable=app.target_var, values=list(app.targets), state="readonly",
                             width=22, font=(FONT, 10))
        combo.pack(side="left", padx=(0, 10))
        app.analysis_combos.append(combo)
        self.mode_var = tk.StringVar(value=self.MODES[0])
        ttk.Combobox(bar, textvariable=self.mode_var, values=self.MODES, state="readonly", width=15,
                     font=(FONT, 10)).pack(side="left", padx=(0, 10))
        self.query_var = tk.StringVar()
        entry = ttk.Entry(bar, textvariable=self.query_var, width=18, font=(FONT, 10))
        entry.pack(side="left", padx=(0, 10))
        entry.bind("<Return>", lambda event: self.search())
        self.size_var = tk.StringVar(value="любой размер")
        ttk.Combobox(bar, textvariable=self.size_var, values=list(self.SIZES), state="readonly", width=12,
                     font=(FONT, 10)).pack(side="left", padx=(0, 10))
        app.button(bar, "🔎  Найти", "Accent", self.search)

    def has_data(self):
        return self.searched

    def get_entries(self):
        return self.results

    def on_analysis_start(self):
        pass   # поиск не зависит от общего анализа

    def on_analysis_done(self):
        pass

    def search(self):
        path = self.app.targets.get(self.app.target_var.get())
        query = self.query_var.get().strip().lower()
        mode = "files" if self.mode_var.get() == self.MODES[0] else "empty"
        if not path:
            return
        min_size = self.SIZES[self.size_var.get()]
        if mode == "files" and not query and not min_size:
            messagebox.showinfo("Что искать?", "Введи часть имени файла (например: .mp4 или отчёт) "
                                "или выбери минимальный размер.")
            return
        if self.job:
            self.job.cancel.set()
        job = ScanJob(path)
        self.job = job
        threading.Thread(target=search_worker, args=(job, path, query, mode, min_size), daemon=True).start()
        self.check(job)

    def check(self, job):
        if job is not self.job:
            return
        if not job.finished:
            self.status.config(text=f"Ищу…  просмотрено папок: {job.files_seen:,}".replace(",", " "))
            self.root.after(150, self.check, job)
            return
        self.job = None
        self.results = job.items
        self.searched = True
        self.draw()
        if self.results:
            self.app.unlock("search")
        if job.failure and self.results:
            self.status.config(text=job.failure)

    def on_deleted(self, paths):
        gone = [normalize(path) for path in paths]
        self.results = [item for item in self.results
                        if not any(is_inside(normalize(item["path"]), folder) for folder in gone)]
        self.draw()


class ChangesTab(Tab):
    """Изменения: что выросло или уменьшилось с прошлого раза. Помогает найти, что съело место."""
    title = "📈 Изменения"

    def __init__(self, app):
        super().__init__(app)
        self.job = None
        self.rows = []      # изменения: {"name", "was", "now", "delta"}
        self.since = None   # когда был сделан прошлый снимок

    def build(self, parent):
        app = self.app
        if not app.targets:
            app.make_targets()
        bar = app.toolbar(parent)
        ttk.Label(bar, text="Где:", style="Page.TLabel").pack(side="left", padx=(0, 8))
        self.target_var = tk.StringVar(value="Моя папка пользователя")
        self.combo = ttk.Combobox(bar, textvariable=self.target_var, values=list(app.targets), state="readonly",
                                  width=24, font=(FONT, 10))
        self.combo.pack(side="left", padx=(0, 8))
        app.button(bar, "📈  Сравнить с прошлым разом", "Accent", self.compare)
        self.info = app.label(parent, "Программа запоминает, сколько весила каждая папка, и в следующий раз "
                              "покажет, что выросло. Нажми кнопку сейчас, а потом через несколько дней.",
                              bold=True, pady=(0, 6))
        self.info.config(wraplength=int(900 * app.scale))
        self.tree = app.make_table(parent, [("name", "Что изменилось", 380, "w"), ("was", "Было", 120, "e"),
                                            ("now", "Стало", 120, "e")], "Изменение")
        self.status = app.label(parent, "", pady=(2, 12))

    def on_show(self):
        self.combo["values"] = list(self.app.targets)

    def restyle(self):
        self.draw()

    def compare(self):
        path = self.app.targets.get(self.target_var.get())
        if not path:
            return
        if self.job:
            self.job.cancel.set()
        job = ScanJob(path)
        self.job = job
        # Считаем заново, с нуля: старые данные из памяти тут не годятся.
        threading.Thread(target=scan_worker, args=(job, {}), daemon=True).start()
        self.check(job)

    def check(self, job):
        if job is not self.job:
            return
        if not job.finished:
            self.status.config(text=f"Считаю…  просмотрено файлов: {job.files_seen:,}".replace(",", " "))
            self.root.after(150, self.check, job)
            return
        self.job = None
        if job.failure:
            self.status.config(text=job.failure)
            return
        now = {item["name"]: item["size"] for item in job.items}
        snapshots = self.app.settings.setdefault("snapshots", {})
        before = snapshots.get(job.path)
        snapshots[job.path] = {"time": int(time.time()), "sizes": now}   # новый снимок для следующего раза
        save_settings(self.app.settings)
        if not before:
            self.rows, self.since = [], None
            self.info.config(text="✅ Первый снимок сохранён. Нажми кнопку ещё раз через несколько дней, "
                                  "и я покажу, что выросло.")
        else:
            changes = []
            for name in set(now) | set(before["sizes"]):
                was, current = before["sizes"].get(name, 0), now.get(name, 0)
                if abs(current - was) >= 100 * 1024:   # мелкие изменения не показываем
                    changes.append({"name": name, "was": was, "now": current, "delta": current - was})
            changes.sort(key=lambda change: change["delta"], reverse=True)
            self.rows, self.since = changes, before["time"]
            total = sum(change["delta"] for change in changes)
            self.info.config(text=f"С {format_date(before['time'])} в «{job.path}» "
                                  f"{'прибавилось' if total >= 0 else 'стало меньше на'} {format_size(abs(total))}"
                                  f"{'' if changes else '. Ничего заметного не изменилось.'}")
        self.draw()
        self.status.config(text="Снимок обновлён. Красным отмечено то, что выросло, зелёным — что уменьшилось.")

    def draw(self):
        self.tree.delete(*self.tree.get_children())
        biggest = max((abs(change["delta"]) for change in self.rows), default=0)
        for change in self.rows[:300]:
            percent = abs(change["delta"]) / biggest * 100 if biggest else 0
            grew = change["delta"] > 0
            sign = "+" if grew else "−"
            self.tree.insert("", "end", text=f" {sign}{format_size(abs(change['delta']))}",
                             image=self.app.bars.get(percent, COLOR_DANGER if grew else COLOR_GREEN),
                             values=(change["name"], format_size(change["was"]) if change["was"] else "новое",
                                     format_size(change["now"]) if change["now"] else "удалено"))


class NeedSpaceTab(Tab):
    """Нужно место: сколько ГБ ты хочешь освободить (например, под игру) и откуда их взять."""
    title = "🎯 Нужно место"

    def build(self, parent):
        app = self.app
        body = ttk.Frame(parent, style="Page.TFrame")
        body.pack(fill="both", expand=True, padx=22, pady=18)
        ttk.Label(body, text="Сколько места тебе нужно? Например, для новой игры.",
                  style="PagePath.TLabel").pack(anchor="w")
        row = ttk.Frame(body, style="Page.TFrame")
        row.pack(anchor="w", pady=12)
        self.need_var = tk.StringVar(value="50")
        entry = ttk.Entry(row, textvariable=self.need_var, width=7, font=(FONT, 14))
        entry.pack(side="left")
        entry.bind("<Return>", lambda event: self.calculate())
        ttk.Label(row, text="  ГБ на диске  ", style="Page.TLabel").pack(side="left")
        self.drive_var = tk.StringVar(value=os.environ.get("SystemDrive", "C:"))
        self.drive_combo = ttk.Combobox(row, textvariable=self.drive_var, state="readonly", width=5, font=(FONT, 11))
        self.drive_combo.pack(side="left", padx=(0, 12))
        self.drive_combo.bind("<<ComboboxSelected>>", lambda event: self.calculate())
        app.button(row, "🎯  Рассчитать", "Accent", self.calculate)

        self.result = ttk.Label(body, text="", style="Page.TLabel")
        self.result.configure(font=(FONT, 20, "bold"))
        self.result.pack(anchor="w", pady=(8, 6))
        self.bar = app.themed(tk.Canvas(body, height=int(18 * app.scale), highlightthickness=0), bg="CARD")
        self.bar.pack(fill="x", pady=(0, 10))
        self.bar.bind("<Configure>", lambda event: self.draw_bar())
        self.details = ttk.Label(body, text="", style="Page.TLabel", justify="left",
                                 wraplength=int(800 * app.scale))
        self.details.pack(anchor="w")
        self.fraction = 0

    def on_show(self):
        self.drive_combo["values"] = [drive["letter"] + ":" for drive in list_drives()]
        self.calculate(quiet=True)

    def restyle(self):
        self.draw_bar()

    def on_analysis_done(self):
        self.calculate(quiet=True)

    def draw_bar(self):
        draw_pill(self.bar, self.fraction, COLOR_GREEN if self.fraction >= 1 else COLOR_ORANGE)

    def calculate(self, quiet=False):
        """Считает, сколько не хватает, и показывает, откуда можно взять это место."""
        try:
            need = float(self.need_var.get().replace(",", ".")) * 1024 ** 3
        except ValueError:
            if not quiet:
                messagebox.showinfo("Нужно число", "Введи число гигабайт, например: 50")
            return
        try:
            usage = shutil.disk_usage(self.drive_var.get() + "\\")
        except OSError:
            return
        shortage = need - usage.free
        if shortage <= 0:
            self.result.config(text=f"✅ Места хватает: свободно {format_size(usage.free)}", foreground=COLOR_GREEN)
            self.fraction = 1
            self.details.config(text="Ничего освобождать не нужно.")
            self.draw_bar()
            return

        app = self.app
        clean = app.tab_of(CleanTab)
        junk = sum(clean.sizes.get(place["key"], 0) for place in clean.places
                   if place["default"] and place["key"] != "bin") if clean.sizes else None
        recycle = clean.sizes.get("bin") if clean.sizes else None
        groups = app.tab_of(DuplicatesTab).groups
        duplicates = sum(group["size"] * (len(group["paths"]) - 1) for group in groups) if groups else None
        analysis = app.analysis
        old = (sum(size for size, _path, stamp in analysis.old if stamp < time.time() - 365 * 86400)
               if analysis else None)
        sources = [("🧹  Мусор и кэши (вкладка «Очистка»)", junk), ("♻  Корзина", recycle),
                   ("👯  Дубликаты (вкладка «Дубликаты»)", duplicates),
                   ("🕰  Файлы, которые не открывали год (вкладка «Старые»)", old)]
        gathered = sum(value or 0 for _name, value in sources)
        lines = [f"{name}: {format_size(value) if value is not None else 'сначала сделай анализ'}"
                 for name, value in sources]
        if gathered >= shortage:
            verdict = "✅ Если убрать всё из этого списка, места хватит!"
        else:
            verdict = (f"Из списка можно набрать {format_size(gathered)}, ещё не хватает "
                       f"{format_size(shortage - gathered)}. Удали ненужные игры и программы "
                       "(вкладка «Приложения») или большие файлы (вкладка «Большие»).")
        self.result.config(text=f"Не хватает: {format_size(shortage)}", foreground=COLOR_ORANGE)
        self.fraction = min(1.0, gathered / shortage)
        self.details.config(text="Откуда можно взять место:\n\n" + "\n".join(lines) + "\n\n" + verdict)
        self.draw_bar()


class AchievementsTab(Tab):
    """Достижения: награды за то, что ты пробуешь разные функции."""
    title = "🏅 Достижения"

    def build(self, parent):
        self.header = self.app.label(parent, "", bold=True, pady=(18, 4))
        self.header.pack_configure(padx=22)
        self.grid_frame = ttk.Frame(parent, style="Page.TFrame")
        self.grid_frame.pack(fill="both", expand=True, padx=18, pady=8)
        for column in range(3):
            self.grid_frame.columnconfigure(column, weight=1, uniform="achievements")

    def start(self):
        self.draw()

    def on_show(self):
        self.draw()

    def restyle(self):
        self.draw()

    def draw(self):
        """Рисует карточки достижений заново: открытые яркие, закрытые с замочком."""
        for child in self.grid_frame.winfo_children():
            child.destroy()
        done = set(self.app.settings.get("achievements", []))
        self.header.config(text=f"Открыто достижений: {len(done)} из {len(ACHIEVEMENTS)}")
        for index, (key, icon, name, description) in enumerate(ACHIEVEMENTS):
            unlocked = key in done
            card = tk.Frame(self.grid_frame, bg=T["CARD"], highlightthickness=2,
                            highlightbackground=T["ACCENT"] if unlocked else T["BORDER"])
            card.grid(row=index // 3, column=index % 3, sticky="nsew", padx=6, pady=6)
            tk.Label(card, text=icon if unlocked else "🔒", bg=T["CARD"], font=("Segoe UI Emoji", 26)).pack(pady=(14, 2))
            tk.Label(card, text=name, bg=T["CARD"], fg=T["TEXT"] if unlocked else T["MUTED"],
                     font=(FONT, 11, "bold")).pack()
            tk.Label(card, text=description, bg=T["CARD"], fg=T["MUTED"], font=(FONT, 9), justify="center",
                     wraplength=int(190 * self.app.scale)).pack(padx=10, pady=(2, 14))


class SettingsTab(Tab):
    """Настройки: доступ к защищённым файлам, оформление, данные."""
    title = "⚙ Настройки"

    def build(self, parent):
        app = self.app
        body = ttk.Frame(parent, style="Page.TFrame")
        body.pack(fill="both", expand=True, padx=22, pady=14)

        def heading(text):
            ttk.Label(body, text=text, style="PagePath.TLabel").pack(anchor="w", pady=(10, 2))

        def note(text):
            ttk.Label(body, text=text, style="Page.TLabel", wraplength=int(780 * app.scale),
                      justify="left").pack(anchor="w", pady=(0, 4))

        heading("🛡  Защита файлов")
        self.protect_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(body, text="Разрешить удалять защищённые файлы и папки (опасно!)",
                        variable=self.protect_var, style="Page.TCheckbutton", command=self.on_toggle
                        ).pack(anchor="w", pady=4)
        note("Обычно программа не даёт удалять важное. Если включить, можно будет отправлять в Корзину: папки "
             "установленных программ (Program Files, ProgramData), папки «Рабочий стол», «Документы», «Загрузки» "
             "и подпапки AppData. Перед каждым таким удалением нужно написать слово УДАЛИТЬ, а сверху окна "
             "будет гореть красная полоса. При выходе из программы настройка выключается сама.")
        note("Всегда защищено, даже при включённой настройке: диски целиком, папки Windows и System32, корни "
             "Program Files и ProgramData, папки пользователей и AppData, файлы подкачки, Python и сама "
             "программа. Их удаление может сломать компьютер.")

        heading("🪟  Окно и трей")
        self.tray_var = tk.BooleanVar(value=app.settings.get("close_to_tray", True))
        ttk.Checkbutton(body, text="Крестик сворачивает программу в трей (значок возле часов)",
                        variable=self.tray_var, style="Page.TCheckbutton", command=self.on_tray_toggle
                        ).pack(anchor="w", pady=4)
        note("В трее программа почти не занимает ресурсов: нажми на значок, и окно откроется. Если выключить "
             "галочку, крестик будет закрывать программу совсем. Закрыть полностью в любой момент можно правой "
             "кнопкой по значку → «Выход» или кнопкой «Выход» в шапке: тогда процесс исчезает целиком.")
        row = ttk.Frame(body, style="Page.TFrame")
        row.pack(fill="x", pady=(2, 0))
        app.button(row, "⏻  Выйти полностью", "Danger", app.quit_app)

        heading("🎨  Оформление")
        row = ttk.Frame(body, style="Page.TFrame")
        row.pack(fill="x")
        app.button(row, "🌙  Сменить тему", "Tool", app.toggle_theme)
        ttk.Label(row, text="Цвет:", style="Page.TLabel").pack(side="left", padx=(8, 6))
        self.accent_var = tk.StringVar(value=app.accent)
        combo = ttk.Combobox(row, textvariable=self.accent_var, values=list(ACCENTS), state="readonly",
                             width=14, font=(FONT, 10))
        combo.pack(side="left")
        combo.bind("<<ComboboxSelected>>", lambda event: app.set_accent(self.accent_var.get()))

        heading("📊  Данные")
        row = ttk.Frame(body, style="Page.TFrame")
        row.pack(fill="x")
        app.button(row, "↺  Очистить график", "Tool", self.reset_history)
        app.button(row, "📂  Файл настроек", "Tool", lambda: reveal_in_explorer(SETTINGS_FILE)
                   if os.path.exists(SETTINGS_FILE) else None)

        heading("ℹ  О программе")
        note("UniTool 2.0 — анализ диска, очистка и удаление в Корзину.\n"
             "Горячие клавиши: Ctrl+1 … Ctrl+9 открывают разделы по порядку.")

    def on_tray_toggle(self):
        self.app.settings["close_to_tray"] = bool(self.tray_var.get())
        save_settings(self.app.settings)

    def sync(self):
        """Ставит галочку в соответствие с настоящим состоянием защиты."""
        self.protect_var.set(ALLOW_SOFT[0])

    def on_toggle(self):
        if not self.protect_var.get():
            self.app.set_allow_protected(False)
            return
        agreed = messagebox.askyesno(
            "⚠ Включить доступ к защищённым файлам?",
            "Ты собираешься разрешить удалять важные папки: программы, Рабочий стол, Документы, AppData.\n\n"
            "Если удалить не то, программы или игры могут перестать работать, и это сложно исправить.\n"
            "Папки Windows, диски и Python по-прежнему останутся защищены.\n\n"
            "Ты точно хочешь включить?", icon="warning", default="no")
        if agreed:
            self.app.set_allow_protected(True)
        else:
            self.protect_var.set(False)

    def reset_history(self):
        if messagebox.askyesno("Очистить график?", "История свободного места будет стёрта.", default="no"):
            self.app.settings["history"] = {}
            save_settings(self.app.settings)
            self.app.tab_of(DashboardTab).draw_history()


def main():
    # Просим Windows не размывать окно на экранах с большим масштабом.
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except (AttributeError, OSError):
        pass  # на старых Windows этой функции нет, и это не страшно

    # Только один экземпляр: если программа уже работает (например, спрятана в трее),
    # второй запуск просто открывает её окно и сразу завершается.
    mutex = kernel32.CreateMutexW(None, False, "Local\\UniTool_SingleInstance")
    if ctypes.get_last_error() == 183:   # 183 — "такой замок уже существует"
        TrayIcon.wake_existing()
        return

    root = tk.Tk()
    App(root)
    root.mainloop()  # окно работает, пока его не закроют
    del mutex


# Эта строчка значит: запускать окно, только если запустили именно этот файл.
if __name__ == "__main__":
    main()
